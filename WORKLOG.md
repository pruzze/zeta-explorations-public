# WORKLOG — zeta-explorations

CONTINUOUS chronological work log, oldest first, grouped by
date. "### Summary" blocks are periodic milestone summaries.
The labels (c1…, Night2 c1…, Day2 c1…) are session references that
are cited from other documents — they are kept for traceability but carry no
shift semantics. (History: was called NIGHTLOG.md up to and including 13/8 and was
structured into "shifts"; converted to a continuous log at Fredrik's
request 13/8.)

---

## 2026-08-11 evening → 12 night

The night shift: the formalization ladder for Lemma 4.4, cycles of ~30 min.

### Cycle 1 (approx. 21:59)
- **Case (iii) formalized, green on the first attempt**: `half_le_log_one_add`
  (log(1+u) ≥ u/2 — program point 3, cleared as a bonus), `near_diag_weight_le`
  (min(T, 2/log((n+j)/n)) ≤ 4n/j), `near_diag_sum_le` (the j-sum ≤ 4(1+log n)).
- **Finding**: the draft's T-cap split in case (iii) is UNNECESSARY — the weight bound
  4n/j holds uniformly via log(1+u) ≥ u/2 and the j-sum converges harmonically.
  A formalization-driven simplification; the draft updated (Lemma 4.4(iii)).
- Remaining in the program: case (iv), lemma44_total, possibly § onward.

### Cycle 2 (approx. 22:34)
- **Case (iv) formalized**: `same_sign_pairs_sum_le` — the mn ≡ ±1 classes via
  an arbitrary residue-class function a(m) (covers both signs in one theorem). Green on
  the first attempt.
- **Gap discovered and closed**: the "+1" term of `ap_rsqrt_sum_le` is too crude for
  λ→1 (the prose needs q^(−1/2) via class elements ≥ q/3). Sharpened version
  `ap_rsqrt_sum_le_of_lb` with class lower bound n₀: ≤ 2√X/q + n₀^(−1/2).
- Remaining: lemma44_total (c3), possibly a sharpened far_pairs via the lb version.

### Cycle 3 (approx. 23:08)
- **Sharpened far pairs done**: `far_class_lower` (the arithmetic — and BETTER than
  the draft's q/3: the + class gives m ≥ q+1 directly via divisibility), `ap_rsqrt_sum_mem_le`
  (the ∧-filter variant), `far_pairs_sum_le_sharp` (case (i) with the q^(−1/2) term:
  ≤ (log X)²(2√X/q + (q+1)^(−1/2))(2√X+1)).
- Three compilation rounds (omega cannot handle variable-modulus divisibility →
  Nat.modEq_iff_dvd'; a cast mismatch √((q+1:ℕ)) vs √((q:ℝ)+1); a
  duplicated end). Full build green: 8698 jobs, 0 errors, 0 sorry.
- Remaining: lemma44_total (requires the AP-harmonic lemma for the (iii) congruence),
  Lemma 4.2 character sums.

### Cycle 4 (approx. 23:45)
- **`lemma44_total` done**: the collecting theorem — (i)-sharp + (ii)-Chebyshev + (iv)
  added up to the draft's bound in a single display. (iii) remains at engine level:
  the Λ assembly requires the j₀-cycle mean value (Σ_n 1/((−2n) mod q)), which belongs
  in the §5 port — honestly noted in the theorem's docstring.
- **`harmonic_Icc_le`** (freestanding) and **`ap_inv_sum_le`**
  (AP-harmonic: Σ_{j≡r(q)} j⁻¹ ≤ 1 + (1+log n)/q) — the engine for
  the (iii) congruence version, ready for the assembly.
- Three compilation rounds (gcongr closed a side goal by itself; the reindexing
  is called Finset.Ico_add_one_right_eq_Icc — found via exact?). Build green.

### Cycle 5 (approx. 00:21)
- **Lemma 4.2 formalized** (new file Lemma42.lean): Mathlib turned out to have exactly
  the right orthogonality (DirichletCharacter.sum_characters_eq + sum_char_inv_mul_
  char_eq). Our subtracted χ₀ forms: `sum_nonprincipal_characters`
  (Σ_{χ≠χ₀} χ(a) = φ(q)·1_{a=1} − 1) and `sum_nonprincipal_char_pairs`
  (the pair version for the m ≡ n classes). Two compilation rounds (the ZMod inverse
  is not the group inverse → ZMod.inv_coe_unit).
- Build green: 8699 jobs, 0 errors, 0 sorry. Remaining for 4.2: the parity-resolved
  version (½[S(a) ± S(−a)] — direct corollaries, c6) and Möbius/primitive.

### Cycle 6 (approx. 00:55)
- **Parity-resolved orthogonality formalized**: `parity_dichotomy`
  (χ(−1) = ±1), `char_neg`, `sum_even_characters` and `sum_odd_characters`
  (2·Σ_{χ even/odd} χ(a) = φ(q)(1_{a=1} ± 1_{a=−1})) — R6's ±1 class structure,
  which the measurement 128 = 2⁷ ≡ −1 (mod 43) confirmed empirically, is now formal.
- Two compilation rounds (sum_sub_distrib needed by rw form). Build green.
- Lemma 4.2 status: full group + pairs + parity done; remaining: Möbius/primitive.

### Cycle 7 (approx. 01:29)
- **The j₀-cycle lemma done**: `cycle_inv_sum_le` — Σ_{n≤X} 1/max(1,(c·n) mod q)
  ≤ (X/q+1)(2+log q) via a Finset.sum_comp fiber partition, coprimality
  cancellation (Nat.ModEq.cancel_left_of_coprime) and the quotient injection.
  This was the last engine for the Λ assembly of (iii).
- Two compilation rounds (my insertion split lemma44_total's docstring;
  Set-builder vs Finset coercion; a cast in the max log). Build green.
- ALL engines (i)–(iv) of Lemma 4.4 are now formalized, including the cycling.

### Cycle 8 (approx. 02:04)
- **FamilyTheorem.lean created**: a formal SPECIFICATION of the main theorem
  `family_averaged_two_thirds` against Mathlib's DirichletCharacter.LFunction
  (the analytic continuation!), in the paper's own statement style (zerosIn set,
  zeroMult via analyticOrderAt, Ncount via tsum, N0simple via ncard,
  height = (log q)^(2+ε₀)). Green on the first attempt; exactly 1 deliberate sorry
  (the theorem). The formal target now exists — the remaining distance = §2–§5.

### Cycle 9 (approx. 02:38)
- The q sweep 211/251/307 started in the background (CLI control added in
  dirichlet_sweep.py). Predictions: q=211 CLEAN (no n≡1 primes below X≈1092 →
  a clean 1/(q−2) test); q=251: the prime 503 ≡ 1; q=307: the prime 1229 ≡ 1.
- Probed the conductor API: DirichletCharacter.conductor + primitiveCharacter
  exist in Mathlib; the Möbius/primitive sum is a ~100-line commitment —
  parked for a later cycle or a future session.
- Result processing happens when the background job notifies.

### Cycle 9b (approx. 02:50) — sweep results + artifact finding
- 211/251/307 done (4.5 min): per-χ Weil 4.5–4.8e-07; the n≡1 predictions came
  true EXACTLY (211: none; 251: the prime 503; 307: the prime 1229).
- **Artifact discovered in the collapse measure**: the ratio collapse/(1/(q−2)) drifted upward
  (1.15 → 2.0) instead of → 1. Cause: the rms over the whole τ grid includes
  the τ≈0 region where the positive coefficients of the restricted ζ sum add
  coherently (a ~2√X spike that grows with q); per-χ sums have random phases and no
  spike. Fix: windowed rms (τ ∈ [18,47]). A full rerun of all seven q is under way.
- fro/N: 1.340/1.351/1.356 — noting a drift just ABOVE 4/3 as L grows;
  to be monitored in the windowed run.

### Cycle 10 (approx. 03:00) — windowed sweep results
- The windowed rms solved the artifact: the clean q (19/101/211) sit stably at
  0.70–0.78 × 1/(q−2) without drift; scaling over one order of magnitude: 13.6×
  measured vs 12.3× predicted. The surviving primes hit the prediction:
  653 → 2.5%, 503 → 9%, 1229 → 12% (43/173 ~ 20% — small q, largest background).
- gevrey-family.md §4b extended with the new table + the artifact note.
- The fro/N drift just above 4/3 at large q noted as a monitoring point.

### Cycle 11 (approx. 03:11)
- **The endgame arithmetic proved**: `Hfun_le` (H(λ) ≤ 2/3 on the band, via
  (λ−1)(λ−3) ≥ 0) and `Hfun_endgame` (H(1−δ) ≥ 2/3 − 2δ) — the arithmetic core
  of the λ→1 mechanism, now formal.
- **The Möbius identity stated** as a spec in FamilyTheorem.lean
  (`sum_primitive_characters_nat`, sorry; for prime q it is already proved
  via the c5 theorem — the bridge is a c12 candidate). Two compilation rounds
  (the div_add_div pattern did not match → le_div_iff₀ rewriting).
- The spec file: 2 deliberate sorries (the main theorem + composite Möbius).

### Cycle 12 (approx. 03:45)
- **The prime-q bridge proved**: `conductor_eq_iff_ne_one` (for prime q:
  primitive ⟺ non-principal, via conductor_dvd_level + eq_one_iff_conductor_
  eq_one) and `sum_primitive_characters_of_prime` — the Möbius identity
  Σ*χ(n) = Σ_{d|q}μ(q/d)φ(d)1_{n≡1(d)} is now a THEOREM for prime q,
  formally linked to the c5 orthogonality. Appendix D.1's prime case: done.
- Three compilation rounds (implicit χ; n % 1 = 0 was missing from the simp set).
- Still exactly 2 deliberate sorries (the main theorem + composite Möbius).

### Cycle 13 (approx. 04:20)
- The A.5 list synced against the theorem list: 36 theorems in total (CauchyEnvelope 6,
  Lemma44 18, Lemma42 6, FamilyTheorem 6), 34 proved + 2 deliberate
  spec sorries. The README's Lean line updated.

### Cycle 14 (approx. 04:52)
- Lint cleanup: Set.mem_setOf_eq → Set.mem_ofPred_eq (2 of them), a no-op push_cast
  removed. The remaining warnings are cosmetic (unused hypothesis names —
  deliberately left, signature changes are not night work). Full build green.
- Smoke test: zeta_gram.py still runs (the identity 5.7e-10 ✓).

### Cycle 15 (approx. 05:26)
- Whole-package build (lake build, incl. Basic): green. 16 commits since 21:30.
- The morning report's draft below; finalized at the 07:30 cycle.

### Summary — 12/8 morning

**The night in one sentence:** 15 cycles, 16 commits, 36 Lean theorems (34 fully
proved, 2 deliberate spec sorries), the q sweep extended to 307 with
the collapse law confirmed, and six genuine findings — of which two simplified/sharpened
the paper draft and one corrected our own measurement tool.

**Lean tally per file:** CauchyEnvelope 6, Lemma44 18, Lemma42 6,
FamilyTheorem 6 (of which the main theorem + composite Möbius = the two deliberate
sorries). The build stayed green through all 15 cycles; every cycle committed.

**The night's six findings:**
1. (c1) The T-cap split in case (iii) is UNNECESSARY — the formalization showed
   that the weight bound 4n/j holds uniformly; the paper draft simplified.
2. (c3) far_class_lower gives m ≥ q+1 in the + class — SHARPER than the draft's q/3.
3. (c2) The "+1 gap": the crude term of ap_rsqrt_sum_le does not suffice for λ→1;
   the sharpened version with a class lower bound gives the q^(−1/2) term that the prose requires.
4. (c9b) The τ≈0 spike artifact: the rms of the collapse measure included the coherent
   ~2√X spike; the windowed rms corrected the scaling law (0.70–0.78 × 1/(q−2),
   stable over one order of magnitude).
5. (c9–c10) The last primes predicted BEFORE the run and hit: 653
   (2.5%), 503 (9%), 1229 (12%) — Lemma G1's error structure in the data again.
6. (c12) The prime-q Möbius identity PROVED (not merely stated) via
   the conductor bridge — Appendix D.1's prime case is now a theorem.

**Other:** the endgame arithmetic Hfun_le/Hfun_endgame proved (c11);
the parity-resolved orthogonality formal (c6) — the theoretical counterpart of the
128 ≡ −1 measurement; the j₀-cycle engine (c7) closed the last (iii) piece.

**Pending outside the night:** the cloud routine trig_01PFUMn1otabAYTBU6NBBjte
checks the inbox for a Goldston/Suriajaya reply Monday 09:00; the follow-up
draft r-5793595380278651071 is sitting in Gmail drafts (attachments from 11/8 —
refresh before sending, a lot has happened since then!).

**Shift ended 07:21. A total of 17 commits during the night (21:30–07:21),
15 work cycles + 3 watch cycles, zero lost builds. Good morning,
Fredrik! ☀️ζ**

## 2026-08-12 day

### Day cycle 1 (approx. 08:30–09:00): THE LAMBDA EXPERIMENT
- Question: is the family window open beyond λ = 1 (→ H(√3) ≈ 84.5%)?
- Literature: support-2 for q-averaged families exists (Özlük 1996;
  Chandee–Lee ALS: 91% simple) but ONLY under GRH → our niche is exactly
  "remove GRH via inertia", the same move the paper made against RH.
- MEASUREMENT (21 primes, λ = 1.0–1.5): the ratio diagnostic R(λ)/R(1) follows
  the Montgomery form to 0.5–1% all the way. NO wall at λ = 1.
  Empirical green light. gevrey-family.md §4c (Part II) written.
- Run 2 (q up to 307, λ up to 1.73 ≈ √3) is running in the background.

### Day cycle 2 (approx. 15:00–15:20)
- **PartII.lean**: four new theorems (2^ω(d) ≤ d, ω ≤ log₂,
  the primeFactors↔congruence bridge, congruent_prime_moduli_le) — 40 theorems
  in total in the project. Green build.
- **Theory refinement** (an honest finding during the formalization): naive
  divisor counting is NOT enough at λ>1 — the q average has to EVALUATE
  the singular-series terms (which build F(α)=1 beyond 1, i.e. exactly the form
  1/λ+λ/3 that the measurement sees). §4c updated. Next: read Özlük 1996
  carefully and map where GRH enters.
- Run 2: 9/17 primes done, notification expected.

### Day cycle 3 (approx. 15:25): RUN 2 DONE — THE WINDOW IS OPEN UP TO √3
- 17 conductors q ∈ [211, 307], λ up to 1.73 ≈ √3: the ratio diagnostic hits
  the taper-corrected Montgomery form to 0.1% AT √3 (0.8189 vs 0.8181),
  and the tracking improves as λ grows. The empirical target H(√3) ≈ 84.5%
  for the family proportion stands confirmed at the available conductors.
- §4c updated with the run-2 table. A cache of zeros for 38 conductors saved.

### Day cycle 4 (approx. 15:30–16:00): THE CLLR READING — MAJOR CORRECTION + 11/12
- Read Chandee–Lee–Liu–Radziwiłł (1211.6725): GRH sits on the ZERO side
  (Lemma 1 + the Montgomery reading); the prime side's ALS evaluation (Prop 1,
  f(α) for |α|<2) looks unconditional. [To verify: no hidden GRH in §§3–5.]
- CORRECTION of my λ interpretation: GUE-F saturates at 1 (f = min(|α|,1)) —
  our 0.1% match to the |α| continuation means DIAGONAL DOMINANCE at small Q
  (the saturation terms ~1/q = our +0.5–1% excess), not GUE confirmation.
- CONSISTENCY FINDING: the certificate with correct GUE-F at λ→2 gives
  2 − 13/12 = 11/12 = EXACTLY CLLR's 91.7%. The Part II target upgraded:
  11/12 UNCONDITIONALLY (simple + on the line), not H(√3) = 0.845.
- §4c rewritten with the correction and the precise GRH-removal map.

### Day cycle 5 (approx. 16:00–16:30): GRH AUDIT OF CLLR, PART 1 (pp. 6–13)
- GRH uses found SO FAR in the prime side's proof:
  (a) Lemma 4 (Σ_p Ψ(p)Φ(p/X)log p/√p ≪ Q^ε for non-principal Ψ —
      the contour shift through L'/L requires GRH per modulus),
  (b) Lemma 7 (S_UE ≪ Q^(1+ε)/C — uses Lemma 4).
- BUT: the object of Lemma 7 is a Σ_{d,Ψ≠Ψ₀}|Σ_p Ψ(p)a_p|² structure = precisely what
  the CLASSICAL LARGE SIEVE bounds unconditionally ((D²+X)Σ|a|², D ~ Q/C);
  the parameter balance C ≤ Q^(1−α/2) looks sufficient for α < 2. Lemma 4's
  principal part: PNT with a classical error term (√X·e^(−c√log) instead of Q^ε) —
  the budget can probably take it. Preliminarily: the prime side's GRH is REPLACEABLE.
- Left to read: pp. 14–20 (the S_L evaluation, more Lemma 4 calls?) before
  the audit verdict is written into §4c.

### Day cycle 6 (approx. 16:30–17:00): THE GRH AUDIT COMPLETED
- All of CLLR read. Complete map: SIX GRH sites — three on the zero side
  (the explicit-formula bridge, Lemma 1, Lemma 9/Montgomery positivity) that
  inertia replaces outright; three on the prime side (Lemmas 4/7/8) that need
  unconditional substitutes.
- KEY INSIGHT: the naive large sieve is NOT enough at α > 1 (the X term
  dominates) — the substitutes need the ALS technology (CIS), which IS
  unconditional. CLLR took the GRH shortcut for the error terms because the theorem
  assumed GRH anyway — the unconditional bookkeeping is undone = Part II's
  work list, now precisely specified.
- Bonus: Özlük's 0.8688 explained (the all-characters overcounting penalty).
- §4c: the full audit verdict written in.

### Day cycle 7 (approx. 17:04): 11/12 IN LEAN
- `gue_integral_left` (∫₀¹(1−α/2)α = 1/3), `gue_integral_right`
  (∫₁²(1−α/2) = 1/4) and **`certificate_support_two`**:
  2 − (1/2 + 1/3 + 1/4) = 11/12 — Part II's target number formally verified with
  real intervalIntegral objects (not just rational arithmetic).
- 43 theorems in total, still exactly 2 deliberate spec sorries.
- Three compilation rounds (id-vs-lambda elaboration in the integral_sub witnesses;
  integral_id lives in the root namespace; a duplicated norm_num).

**Day c8 (17:4x):** Draft v0.4 — new section "Part II (outlook)": the measured
window (0.1 % at √3), the 11/12 consistency, the GRH audit's six-point map,
the work list (i–iv), the price (unconditional 11/12 − ε, simple + on the line).
Artifact republished (label part-II-outlook). Commit ad9bcaf.

**Day c9:** README Phase 5 table — dirichlet_lambda.py, the CLLR audit,
the 11/12 consistency, PartII.lean, draft v0.4. Commit c79998b.

**Day c10 (18:0x):** Per-q excess analysis, 46 conductors (29–307, eight new
small ones). NULL RESULT — and a lesson: the weighted fit screamed "51σ" at the
1/q coefficient but the error formula was broken; OLS + bootstrap give
β = +0.15 ± 0.38 at √3 (nothing) and a constant +0.8 % ± 0.3 at λ = 1.4.
Documented honestly in gevrey-family.md §4d including the debugging.

**Day c11 (17:5x–18:1x):** CLLR §3 read deeply (pp. 5–16). Three findings that
refine the audit: (1) the prime side's three GRH sites collapse into ONE
primitive P(Ψ) that is only used in family mean squares; (2)
orthogonality + a Lemma G1 count close them unconditionally for support
α ≤ 1; (3) the saturation main term f(α>1) = 1 is ALREADY unconditional (residue
at s=1 in S_{L₀}) — GRH sits only in the error control. The frontier is exactly
two E terms in the regime X ≫ d². gevrey-family.md §4e.

**Day c12 (17:5x):** [filled in afterwards on 13/8 — the log line was missing]
The draft's Part II section sharpened with the c11 findings: the site collapse to
M(d), the unconditional saturation main term, "needed in exactly two error
terms and nowhere else". Commit ff2dda3; artifact republished
(label part-II-sharpened).

**Day c13 (17:5x–18:0x):** The M(d) engine Lean-formalized:
`family_bilinear_orthogonality` in PartII.lean — the exact identity
Σ_{χ≠χ₀}(Σa·χ)(Σb·χ⁻¹) = φ(q)·diag − (Σa)(Σb) for weight functions
supported on units. This is the §4e primitive in finite form: with b = conj(a)
the left-hand side is M(q), and the positivity of each |·|² makes the diagonal
an upper bound. Compiled on the second attempt (name qualification +
sum_sub_distrib rewriting). 44 theorems in total, full build green.

**Day c14 (18:3x):** The norm corollary in Lean: `char_inv_eq_conj`
(χ(y⁻¹) = conj χ(y) on units via ‖χ‖ = 1 + RCLike.inv_eq_conj),
`family_mean_square` (M(q) = φ(q)·Σ|a|² − |Σa|², via the bilinear
identity with b = conj a and cast descent to ℝ) and
`family_mean_square_le` (M(q) ≤ φ(q)·the diagonal — the Lean form of the
§4e bound). Three compilation fixes: heredoc after namespace end
(→ variable (q) + moved end), rw trouble in char_inv_eq_conj
(→ Eq.trans), eq_inv_of_mul_eq_one_LEFT vs RIGHT. **47 theorems**,
full build green.

**Day c15 (18:3x):** The draft's A.5 inventory updated: the Part
II layer added (the 11/12 arithmetic, the q-average kernel,
the M(d) engine, the norm corollary), tally 47 theorems / 45 proved / 2
spec sorries. Artifact republished.

**Day c16 (19:0x):** The Özlük hunt: the original is paywall-locked
(ScienceDirect 403), but CLLR §5–6 reproduces the whole argument — a complete
GRH map written (gevrey-family.md §4f): two zero sites (the Fejér
pairing (5.1) + the multiplicity trick) with known inertia
replacements, the prime site = the §4e map, the imprimitive bookkeeping
(0.8688 → 11/12), and the ladder Özlük → CLLR → our unconditional target.

**Day c17 (19:1x):** The M(q) identity verified numerically
(`mq_check.py`): rel. diff 0 / 0 / 3.2e-12 for (q,X) = (101,10⁴),
(45,5·10³), (13,10⁵) — including composite q via CRT characters, the same
identity as the Lean theorem family_mean_square. Bonus observation: M(q)
is the variance of the prime class weights (the PNT-in-AP signal), the ratio to the
diagonal bound 10⁻⁴–0.04 — the bound is generous, as the theory wants.

**Day c18 (19:5x):** The dispersion sketch written (gevrey-family.md
§4g): dyadic bookkeeping shows that the large sieve unconditionally closes
everything ABOVE the crossover point E₀ = Q^{(α−1)/2}√C; the hard region is
d < E₀ where the bottom (d = O(1)) is Siegel–Walfisz-limited — hence
the small-d pieces must be EVALUATED within the family (ALS/dispersion, BFI style),
not bounded per d. Consistency prediction written down: the dispersion should
give zero new main terms (the saturation terms are already unconditional).
README line for c16–c18.

**Day c19 (20:2x–20:4x):** Two things. (1) An HONEST CORRECTION to §4g:
the c18 bookkeeping had a slip — the per-block bound is (E + X/E)·Σa²
(not (1+X/E²)·log X), so the crossover point is E₀ = √X = Q^{α/2}, not
Q^{(α−1)/2}√C. The hard region's excess ≈ X against a budget Q^{1+ε}/C —
qualitatively the same conclusion, quantitatively a larger region. (2) The profile
MEASURED (mdd_profile.py, X = 10⁶, M* via Möbius — character-free thanks
to the c13 identity): V*(E) linear in E all the way (κ = 0.05–0.29),
the sieve gap 3.6·10⁶× at E = 2 → ~14× above E₀ = 1000. The truth is
kind everywhere; the wall is provability's, not reality's. §4g:1b.

**Day c20 (20:3x):** The ratio V*_measured/V*_random-phase quantified: it follows
the Montgomery–Soundararajan form log E/log X (0.61 measured vs 0.60
predicted at E = 4096; a dip of 0.10 at E = 8–16). Primes in dense
classes are more regular than random → extra margin for the dispersion
below E₀. §4g:1c + mdd_kappa.py.

**Day c21 (21:1x):** The draft's Part II section updated with the
quantified dispersion situation ("The dispersion frontier, quantified"):
the E₀ = √X crossover point, the profile measurement (3.6·10⁶× gap at E = 2, ~14×
above E₀), the MS ratio log E/log X, the zero-new-main-terms prediction.
Consistency reading of §4c–§4g: the sweeping "X ≫ d² at both sites" of §4e(3)
made precise with a pointer to the corrected §4g:1. Artifact republished
(label dispersion-map).

**Day c22 (22:1x):** [filled in afterwards on 13/8 — the log line was missing]
The memory file zeta-explorations.md updated with the evening's findings (E₀,
the profile measurement, the MS ratio, the Özlük map, mq_check) — the only cycle
without a repo commit, hence the missed line.

---

### Summary — 12/8 evening

Good evening Fredrik! The day shift is over — 22 cycles from the morning's question
("can our route push the bound?") to a quantified map of exactly
what is required. Here is the day in three acts.

## The morning: from the λ experiment to 11/12

The question this morning was whether the family window carries beyond λ = 1. The measurements
(46 prime conductors, zeros cached) showed the ratio diagnostic following
the Montgomery form to 0.1 % at λ = √3. The hunt for an explanation led
to Chandee–Lee–Liu–Radziwiłł (2012): on GRH, 11/12 ≈ 91.7 % of
primitive Dirichlet zeros are simple. And then came the day's first
real finding: **our rank–trace certificate fed with GUE pair correlation
at support 2 gives exactly 2 − 13/12 = 11/12 — the same number.** Machine-checked in
Lean (certificate_support_two, real interval integrals). Our
machine reproduces their result when fed with their F — and
its inertia reading would put "on the critical line" on top of their
"simple". The target crystallized: **unconditional 11/12 − ε, simple + on
the line** — beyond the ζ method's ceiling (0.682) and beyond what CLLR gets even
on GRH.

## The afternoon: the Lean day

The GRH audit of CLLR gave 6 use sites — and the deep reading (c11)
collapsed them: the prime side's three sites all use ONE primitive,
the family mean square M(d) of prime sums. It was formalized:

- `family_bilinear_orthogonality` — the M(d) engine as an exact identity
- `char_inv_eq_conj` — χ(y⁻¹) = conj χ(y) on units
- `family_mean_square` — M(q) = φ(q)Σ|a|² − |Σa|²
- `family_mean_square_le` — the unconditional diagonal bound

**47 theorems in total, 2 deliberate spec sorries, the build green.** And
the identity is not decoration: it made the evening's profile measurement
character-free (no character matrix was needed — just class binning).
Draft v0.4 with the Part II outlook, the A.5 inventory, README Phase 5.

## The evening: the map and two honest corrections

**The Özlük map (c16).** The original is behind a paywall, but CLLR §5
reproduces the whole argument. Result: BOTH zero sites of the Özlük route
(the Fejér pairing and the multiplicity trick) have known
inertia replacements — that is the paper's main move, which Part I has already
built at the family level. The ladder: Özlük 86.9 % (GRH, all χ) → CLLR
91.67 % (GRH, primitive) → our target 91.67 % unconditional + on the line.

**The dispersion situation (c18–c19).** Dyadic bookkeeping of the two
E terms: the large sieve unconditionally closes ALL moduli blocks
d ≥ E₀ = √X — even at the α > 2 threshold. The hard region is d < √X, and
at the bottom (fixed character, d = O(1)) stands the Siegel–Walfisz wall: there is no
per-modulus route, the small-d pieces must be EVALUATED inside
the family average. That is the ALS philosophy, and now we know exactly where it
is needed and why.

**The measurements (c19–c20).** The profile V*(E) measured for X = 10⁶, all
d ≤ 8192: the truth is linear in E through the whole scale while the sieve's
allowance explodes below E₀ — a gap factor of 3.6·10⁶ at E = 2, ~14
above the crossover point. And the ratio to random phase follows the
Montgomery–Soundararajan form log E/log X (0.61 measured, 0.60
predicted at E = 4096): primes in dense classes are MORE REGULAR than
random. The wall is provability's, not reality's — and below E₀
there is extra margin.

## The honesty department

Two corrections were made today, both documented as they were found:

1. **c10:** my weighted LS error formula was broken and screamed "51σ" at a
   1/q coefficient. OLS + bootstrap gave the truth: a null result
   (β = +0.15 ± 0.38). The per-q analysis cannot resolve
   the saturation terms at q ≤ 307.
2. **c19:** the c18 bookkeeping had an arithmetic slip — the crossover point is
   E₀ = √X = Q^{α/2}, not Q^{(α−1)/2}√C. Qualitatively the same conclusion,
   quantitatively a larger hard region.

## The state of play

- **Proved (Lean, 47 theorems):** the 11/12 arithmetic, the q-average
  kernel, the M(d) identity + the diagonal bound, everything from the night.
- **Map (§4e–§4g):** the GRH sites collapsed into M(d);
  the saturation main term already unconditional; the crossover point E₀ = √X measured;
  consistency prediction: the dispersion should give zero new main terms.
- **Remaining:** the dispersion bookkeeping (i)–(iv) in §4g:4 — dualize
  below E₀ into Kloosterman form, verify the μ(c) twist, SW only for
  main-term separation, stitch together with the sieve. That is a real paper,
  not one evening. But it is now a SPECIFICATION, not a hope.

Repo: 12 commits today (ad9bcaf → ff5e0c0 + this one). Artifact
updated. The memory is up to date. Good night! ζ

---

## 2026-08-12 night → 13

**Night2 c1 (23:1x–23:3x):** THE INERTIA PORT written
(`part2-inertia-port.md` v0.1) — the modularized theorem: under
Hypothesis P(λ) (family trace + second moment with saturated F, ONE named
assumption, no zero-side statement) the unconditional
avg proportion simple+on-the-line ≥ H₂(λ) − o(1) holds. And the gem of the derivation:
the certificate function has the closed form **H₂(λ) = 1 − 1/(3λ²)**
— EXACTLY Özlük/CLLR's Lemma 9 function (their Fejér kernel gives
1 + 1/(3α²)). Verified numerically to 2e-16 on [1,2]; endpoints
2/3 and 11/12 (Lean-checked); H₂′ = 2/(3λ³) > 0. The rank–trace
certificate IS Montgomery's trick in inertia language, term by term —
but without mentioning γ, hence the GRH freedom, plus the on-the-line bonus.
The zero side is therefore DONE (ports from Part I §2, λ² constant in
the tail); all that remains is the prime side's dispersion program.

**Night2 c2 (23:1x–23:2x):** The H₂ certificate in Lean (PartII.lean):
`mF_integral_left` (∫₀¹(λ−β)β = λ/2 − 1/3, a real interval integral
with generic λ), `mF_integral_right` (∫₁^λ(λ−β) = (λ−1)²/2),
`certificate_closed_form` (2 − m_F(λ) = 1 − 1/(3λ²), field_simp+ring),
`certificate_one` (2/3), `certificate_two` (11/12), `certificate_mono`
(monotonicity via one_div_le_one_div_of_le). One fix (lam·(1/2) is not syntactically
lam/2 → ring after norm_num). **53 theorems**, full build green.

**Night2 c3 (23:2x–23:5x):** THE COUNTING CLOSURE in Lean:
`family_mean_square_counting` — the M(q) mean square of arithmetic
weights on [1,X] ≤ φ(q)·(⌊X/q⌋+1)·Σ|aₙ|², i.e. the core of §4e(2)
machine-checked by composing family_mean_square_le (c14),
per-class Cauchy–Schwarz (sq_sum_le_card_mul_sum_sq) and ap_count_le
(the night's first Lean theorem!) via fiberwise summation over ZMod q.
Three compilation rounds: the heredoc \\n trap (again!), binder type inference
((n : ZMod q) became an annotation, not a cast — fix: fun n : ℕ =>),
exact_mod_cast → exact. **54 theorems**, full build green.

**Night2 c4 (00:0x):** The LaTeX skeleton written
(`latex/family-theorem.tex`, amsart): abstract, setup, Theorem*,
the zero side's lemmas (2.1–2.5), the prime side's (3.1, 4.2–4.4), assembly
+ endgame, the gap situation, and the Part II section with H₂ = 1 − 1/(3λ²) and
the modular theorem. References: the paper, CLLR (with the QJM reference),
Özlük, CIS. No TeX distribution on the machine (pdflatex missing) —
the source is the deliverable; compilation will have to happen at Fredrik's end or after
`brew install --cask mactex-no-gui` some other day.

**Night2 c5 (01:0x–01:2x):** The dualization written (§4h): Route A
(Lavrik/BDH averaging — an unconditional log gain, E ≥ √X(log)^{−A/4}, and
above all: it EVALUATES the singular-series aggregate = the saturation terms,
turning the zero-new-main-terms prediction into a verifiable computation);
Route B (Kloosterman per block — structurally insufficient: the range is
E^{2−δ} < X by definition below E₀); THE SYNTHESIS: the d blocks are the wrong
family — the effective modulus is cd ≍ Q and X < Q^{2−δ} = exactly
the ALS range; the dispersion should be run on the joint
(c,d) arrangement with the μ(c) twist as a divisor weight. Work items
(i)–(iv) made precise; (ii), the weight bookkeeping, is the unpublished
core. The same conceptual move that saved Part I's trace:
the family, not the blocks.

**Night2 c6 (02:0x):** README Phase 6 table (the inertia port, 54 theorems,
LaTeX, the §4h synthesis); the draft's Part II section got the modular
theorem with the H₂ formula and a pointer to part2-inertia-port.md. Artifact
republished (label inertia-port).

---

### Summary — 13/8 morning

Night shift 2 (23:11–02:08 of active work, then a rest phase; a couple of
rest-phase wake-ups were lost to API 529 — no work lost, everything
was committed). Six cycles, following Fredrik's plan 1 → 4 → 3 → 2.

## The main finding: H₂(λ) = 1 − 1/(3λ²)

The inertia port (plan item 1) is DONE as a document
(`part2-inertia-port.md` v0.1). The core: the rank–trace certificate with
saturated pair correlation F = min(|β|,1) at bandwidth λ ∈ [1,2] has the
closed form

    H₂(λ) = 2 − m_F(λ) = 1 − 1/(3λ²),

which is EXACTLY Özlük/CLLR's Lemma 9 function (their Fejér kernel gives
1 + 1/(3α²), i.e. proportion ≥ 1 − 1/(3α²)). Our certificate is thus
Montgomery's trick in inertia language, term by term — but it never
mentions the ordinates γ and therefore does not need GRH, and it certifies
"on the critical line" into the bargain. Endpoints: H₂(1) = 2/3 (continuity
with Part I), H₂(2) = 11/12. Monotone: H₂′ = 2/(3λ³) > 0.

**The modular theorem:** under ONE named prime-side hypothesis P(λ)
(family trace + second moment; no zero-side statement at all), the unconditional
avg proportion simple+on-the-line ≥ H₂(λ) − o(1) holds. The zero side is
COMPLETE (everything is ported from Part I §2; the only λ-sensitive constant is
the tail's D₀, which gets a factor λ² ≤ 4). What separates the family from
an unconditional 11/12 is now solely the hard region of P(λ).

## Lean (plan item 4): 54 theorems

+7 during the night, build green, still exactly 2 deliberate
spec sorries:
- `mF_integral_left/right` — the m_F integrals with generic λ
- `certificate_closed_form` — 2 − m_F(λ) = 1 − 1/(3λ²)
- `certificate_one/two/mono` — 2/3, 11/12, monotonicity
- `family_mean_square_counting` — the α ≤ 1 core: the M(q) mean square
  ≤ φ(q)(⌊X/q⌋+1)Σ|aₙ|² by composing the night's earlier engine
  with per-class Cauchy–Schwarz and ap_count_le. §4e(2) is thereby
  machine-checked, not merely sketched.

## LaTeX (plan item 3)

`latex/family-theorem.tex` — an amsart article form of Part I +
the Part II outlook, with real references (CLLR's QJM number, Özlük,
CIS). NOTE: pdflatex is not on the machine, so source only — say
the word if I should install BasicTeX (~100 MB) and I will build the PDF.

## The dispersion start (plan item 2): §4h

The dualization of the blocks below E₀ thought through and written down:
- **Route A (Lavrik/BDH averaging):** unconditional, gives log gains
  (E ≥ √X(log)^{−A/4}) — a marginal extension, BUT it evaluates
  the singular-series aggregate = the saturation terms, so
  the zero-new-main-terms prediction becomes a verifiable computation.
- **Route B (Kloosterman per block):** structurally insufficient —
  the range is E^{2−δ} and below E₀ we have X ≫ E² by definition.
- **The synthesis (the night's most important insight):** the d blocks are the wrong family.
  They came out of the Möbius expansion paired with the c sum under cd ≍ Q —
  effective modulus Q, and X = Q^α < Q^{2−δ} is EXACTLY the ALS range.
  The dispersion should be run on the joint (c,d) arrangement.
  The same conceptual move that saved Part I's trace: the family, not
  the blocks. The open paper work is item (ii): the weight bookkeeping of the
  μ(c) twist (≪ d(m)/φ(m) — it ought to be sieve-adapted, but that is
  the unpublished core).

## The state of play in numbers

10 commits tonight (12aecd8 → 5d9f614 + this one). Lean 54/2. Artifact
updated (label inertia-port → morgonrapport-0813). README Phase 6.
Monday 09:00: the cloud routine checks for a Goldston/Suriajaya reply;
the follow-up draft's attachments need a refresh before sending (the repo
has grown considerably since 11/8).

**Morning 13/8 (08:0x):** TeX in place — the BasicTeX cask required sudo,
so Tectonic 0.17.0 via brew instead (self-contained, downloads packages on
demand). `latex/family-theorem.pdf` built on the first attempt (97 KiB),
delivered to Fredrik. Build command: `tectonic family-theorem.tex`.

---

## 2026-08-13 (plan-driven, PLAN.md)

**Day2 c1 (10:1x–10:4x):** PLAN.md + PLAN-HUMAN.md created (Fredrik's
wish: a plan with checkboxes + a human plan). CIS deep reading
part 1 (pp. 1–13): a MAJOR clarification — the "unpublished
weight bookkeeping (ii)" of §4h is published: CIS §§3–6 do exactly the joint
(c,d) arrangement, including the Δ₀ cancellation (Lemma 4.5) which IS
the zero-new-main-terms mechanism. The open core narrows to the Type
II pieces at N ∈ (Q, Q^{2−ε}) (free coefficients are covered only up to
Q^{1−ε}, Thm 2.2; structured (2.5) coefficients up to Q^{2−ε},
Thm 2.3/2.4). A new strategic candidate noted: Levinson-in-inertia
(mollify the Gabor states → the moments land in CIS's unconditional
class). §4i; the PLAN C track updated with (ii′)/(ii″).

**Day2 c2 (10:2x–10:5x):** CIS §§5–7 read. The EXACT localization of the
GRH dependence found (§4i:5): SS* requires analytic continuation of
A_d(s,χ) to σ = 0 without poles; for Λ weights the series is −L′/L with
poles at every zero → GRH is pole-field information, not error-term
technique. SS₂, by contrast, is free+unconditional throughout N ≤ Q^{2−2ε}
(Prop 5.1). An opening: Levinson-in-inertia (ii″) upgraded to
MAIN CANDIDATE — mollified Gabor states retain inertia
(positive weights) and put the moments in CIS's unconditional class.
The PLAN C track updated.

**Day2 c3 (10:5x–11:2x):** [CIS] 1105.1177 read (pp. 1–6). (1)
Benchmark: 56 % simple+on-the-line unconditionally (κ′ = 0.5865
optimized), the SAME polylog-T window as ours; later ~60.4 %. (2)
A MAJOR insight: Part I's 2/3 BEATS the record class — the family analogue of
the paper's 67 % > Levinson's 41 %. Part I is a record claim, not
merely a method export. (3) An honest obstacle for Levinson-in-inertia:
mollification does not extinguish any L′/L poles (the trace is still a
zero sum); Levinson avoids zero sums via Littlewood. (ii″)
split into the exact subquestions a/b, downgraded from main candidate. (4)
The ladder updated: 56 → 60.4 → 66.7 (Part I) → 88.9 (P(√3)) → 91.7
(P(2−)). §4j; a PLAN B′ section added.

**Day2 c4 (10:2x):** The Sono number verified from the source (arXiv:
2105.07422: 61.07 % on the line, 60.44 % simple+on-the-line, Feng
mollifier). The record-class context written into the draft's §1
("Context") and the article's abstract; references CIS2 + Sono added;
the PDF rebuilt. PLAN B′ item 1 done (NOTE.md remains).

**Day2 c5 (11:0x):** (a) NOTE.md §8 postscript (the record ladder,
the Part II certificate, the Lean situation); (b) both artifacts republished
(record-class); (c) the Gmail follow-up draft r-5793595380278651071
TEXT-UPDATED (the record class as item 1, H₂/the pole field as item 2;
draft only, never sent). The PDF attachment has to be dragged in manually —
flagged with a warning in PLAN-HUMAN (base64 inline via MCP was judged
a corruption risk). PLAN B′ complete.

**Day2 c6 (11:0x–11:3x):** A deep-thinking cycle (§4k). (ii″a) answered
NEGATIVELY with reasons: continuous |LM|² forms are PSD — the atomic structure of the
Weil form IS the certificate's mechanism, the Λ weights intrinsic
(a Landau density curiosity noted). (ii′) made concrete as
THE BV PATTERN: contour residues counted with a log-free family zero density
(a small conductor family K = Q/C!), the exponent battle written out — fine at β → 1
(Q^{λ/2}, λ < 2), naively failing at β ≈ ½ where the rescue is
the (m/n)^{iγ} oscillation in the outer bilinear sum
(MV/Halász averaging). A four-step work program. A new main track in PLAN.

**Day2 c7 (11:5x–12:2x):** BV step 1 (§4l): the residue expansion exact
(three layers MT×MT / MT×ρ / ρ×ρ′, ŵ and f concentration onto
low-lying ones). THE DAY'S BIGGEST: the reduction observation — all layers
live in the aux family k ≤ Q/C where the prime length Q^λ has RELATIVE support
λ/2 < 1 = the unconditionally proved regime; the method calls
itself one level down with halved support and bottoms out in one step. P(λ)
would be reduced to already-proved + a density tail. Four possible holes
honestly listed (H1 ε_C uniformity, H2 the amplification, H3 the
test class, H4 the positivity). If it holds: 11/12; if partially:
a new record anyway.

**Day2 c8 (12:0x):** H4 attacked and DOWNGRADED from most likely
breaker (§4m): CS in the (k,χ) average embeds the non-sign-definite
pair layer into genuine positive |one-level sums|² forms at aux support < 1;
the budget arithmetic works out by a hair ((Q/C)log³ against Q^{1+ε}/C). Remaining:
the f splitting into product atoms (bookkeeping) + the X^{2(β−½)} diagonal → H2.

**Day2 c9 (12:1x–12:4x):** H2 rigorously (§4n): the density route is DEAD by a
black-and-white computation (g(1) = λ > 1 ∀λ > 1; the power requirement meets
the no-power-savings wall — even DH is insufficient; this is NOT BV, which
settles for log gains). A REPLACEMENT found: the explicit formula exactly —
the amplification X^{|β−½|} ≤ √X is Part I's STRIP FACTOR and is tamed by
the same Gevrey margin mechanism (Prop 4.2/Lemma 2.4). H2+H3 merge
into one design task: the Gevrey margin of the aux tests. The recursion's
self-consistency strengthened (the tail machine is reused one level down). H5
discovered: the write-up must be against CLLR's actual objects, not
the CIS analogy.

**Day2 c10 (13:4x):** Consolidation: `part2-dispersion-draft.md` v0.1
— all of the day's insights into ONE open theorem (Lemma D: SS₁(Λ×Λ) ≪
Q^{1−δ′} unconditionally) with a five-step program (zero expansion →
AGGREGATION not blocks [§4l refinement: the point is that the aggregate family's range
K² ≥ X] → CS positivity → the explicit formula as an identity with
strip-factor Gevrey → the support-<1 engines), a risk register H1–H6
(H6 new: a circularity audit, top priority) and a falsifiable
zero-new-main-terms prediction. Next: the H6 audit.

**Day2 c11 (13:4x–14:0x):** The H6 audit (§4o): NO circularity
(the steps are identity/inequality/proved) — but the audit isolated the
program's real main risk H7: the k = 1 conductor in the aggregate is ζ
itself, whose Z term lacks family cancellation (the old wall at
the bottom). Decided by normalization: does the ζ content belong to
the main terms (the pattern from −1/(q−2) speaks for it) or does it blow
the budget? GO/NO-GO measurable numerically with Odlyzko data — planned.
Risk register + PLAN updated.

**Day2 c12 (13:5x–14:1x):** THE H7 GO/NO-GO MEASUREMENT: first a false alarm
(ratio 2.3–7.4 over budget) which turned out to be the PNT main term —
i.e. scenario (a) CONFIRMED: the dangerous part of the k=1 content BELONGS
to the main terms and is subtracted exactly. After subtraction:
residual O(1) (0.6–1.3) against a budget of 17–93, the margin GROWING with X
(0.068 → 0.019). **GO.** The program's main risk moves to the
H5 write-up itself. k1_choke.py + log committed.

**Day2 c13 (14:1x):** The H5 ledger started (dispersion-draft §5):
object mapping CLLR ↔ CIS line by line — the split and the manoeuvres
identical (a renaming U/L ↔ Δ″/Δ′), the core delta being CLLR's GRH lemmas ↔
CIS's Ψ₂/Ψ₁ splitting. Two mechanical open lines (the τ twist through
(2.3)/(7.5); Δ₀+Prop 5.1 under W weight+twist), after which ALL
mathematical risk is concentrated in Lemma D's five steps. 

**Day2 c14–c15 (14:0x):** Both mechanical H5 lines closed
(dispersion-draft §5.1–5.2): (i) the τ twist through (2.3)/(7.5) with
polylog losses (derivative factors (1+τ)^{i+j}, a phase shift in
the contour decay); (ii) the Δ₀ cancellation is a coefficient-blind pointwise
identity (survives everything), Prop 5.1 uses only |a| +
separation mass. THE LEDGER IS COMPLETE except for Lemma D itself — all
mathematical risk in the five steps; next: write them as ONE coherent
proof attempt (v0.2).

**Day2 c16 (14:1x–14:4x):** Lemma D v0.2 — a coherent
proof attempt (dispersion-draft §6): step 3 EXECUTED (ν splitting,
mass polylog, CS per ν), steps 4+5 executed in the forward direction
(the aggregate square expanded: diagonal ≪ K·polylog ✓; off-diagonal
= a divisor-kernel-weighted pair sum (★)). The first pass at (★) FAILS with
Q^{λ−1} in absolute value — BUT the Ŵ damping min(T,1/|log p/r|) is
still there: the crux reduced to ONE concrete computation (★★) = a D_ω-weighted
Lemma 4.4 (our four cases, aggregated modulus). Next cycle: run
the four-case computation. If it goes through: Lemma D is a theorem modulo write-up.

**Day2 c17 (14:2x–14:5x):** The (★★) four-case computation: an HONEST NO —
the region |h| ≤ X/T alone gives X·polylog (deficit Q^{λ−1});
aggregated small moduli do not thin out (p ≡ r mod 2 = almost all pairs);
sieve upper bounds save only constants. H4 WITHDRAWN: the CS envelope
loses the family cancellation, the square's off-diagonal is
twin-prime hard. THE DAY'S REAL YIELD: the four-wall map (R1
crossover / R2 power-vs-log / R3 pair correlation / R4 pole field) with
a closed circle — Lemma D is now an EXACTLY mapped open problem with
a single direction not ruled out: aggregate-level Kloosterman (Weil is
power-saving, the aggregate modulus ≍ Q, X < Q²). 11/12 stands as a pure
conditional theorem (the modular theorem); the unconditional frontier = the map.

**Day2 c18 (14:3x–15:0x):** The last exit examined and locked (§8):
(self-check: the gap support h ≳ Q^{1−ε} of the Ψ₁ kernel does not change R3 —
the dominant gaps lie at X/T; the c17 conclusion robust, the label
"twin-prime" corrected to "large-shift pair correlation").
Completion/Vinogradov: a √k gain only for k ≤ X^{2/5} ⟺ λ ≥ 5/2 —
out of range. BFI/Zhang: requires a fixed residue class; the variance type lacks
technology. LEMMA D: open beyond current technology (its proof
would be a headline of its own). The map is the deliverable. Pivoting to the A/B tracks.

---

### Summary — 13/8 afternoon (c1–c19)

The day's arc in one sentence: from "the CIS bookkeeping exists" in the morning,
via the record-class discovery and the reduction leap at midday, to
an HONESTLY closed circle in the afternoon — Lemma D is an exactly
mapped open problem beyond current technology, and the map is
the deliverable.

Lasting results after day 2:
1. Part I = record class (66.7 % > 60.44 % published), written in
   everywhere including the updated mail draft (PDF attachment flagged manual).
2. The modular theorem (zero side complete, H₂ = 1 − 1/(3λ²), GRH-free)
   + Lemma D as the only remaining prime-side statement.
3. The GRH dependence SURGICALLY localized: the L′/L pole field in
   the ALS contour (not "error terms that need help").
4. The four-wall map with a closed cycle + the last exit locked + the GO-measured
   k=1 choke point — an obstruction analysis with independent value.
5. Two honest withdrawals documented in real time (the H4 optimism,
   the twin-prime label) — the §7 self-check against the exact core held.

**Day2 c20 (14:4x):** LaTeX v0.6: a new Section 9 "Lemma D and the
four-wall map" — the open theorem, the structural localization of the
GRH dependence, the four walls with a closed cycle, the k=1 audit GO and
the equivalence "Lemma D ⟺ progress on variance BFI". PDF rebuilt.
Artifact republished (four-walls).

**Day2 c21 (14:4x–15:1x):** THE COMPOSITE MÖBIUS SORRY PROVED! Three new
theorems in FamilyTheorem.lean: `conductor_changeLevel_of_isPrimitive`
(conductor invariance under induction — MISSING from Mathlib, proved
via mem_conductorSet_iff_conductor_dvd + changeLevel_injective in
both directions), `sum_conductor_fiber` (the induction bijection as a
sum_bij with the subst trick for the dependent type),
`sum_primitive_characters_nat` (the main identity: conductor partition
→ fiber bijection → Möbius inversion on the divisor-closed set {d ∣ q}
via sum_eq_iff_sum_smul_moebius_eq_on + antidiagonal conversion).
Two compilation rounds (changeLevel_trans direction, units cast,
antidiagonal form). **56 theorems, ONE sorry left (the main-theorem spec,
deliberate).** Appendix D.1 is now machine-proved — a PLAN A item done.

**Day2 c22 (15:1x):** Tally update everywhere (56 theorems / 1
deliberate sorry; Appendix D.1 machine-proved end-to-end), PLAN-HUMAN
got the Mathlib PR opportunity (the conductor invariance lemma is missing
upstream). Artifact republished (label mobius-proved).

**Day2 c23 (15:0x):** LaTeX v0.7: full proofs for Lemma 3.1
(averaged trace — explicit formula, archimedean part per parity,
the AP count with Lean footnotes), Lemma 4.2 (character sums + parity)
and Lemma 4.3 (the diagonal with the q-power subtraction). PDF built.

**Day2 c24 (15:1x):** LaTeX v0.8: Lemma 4.4's full four-case proof
(far/near/near-diagonal/same-sign) with the Lean tally in footnotes —
including the formalization finding that the T-cap split is unnecessary (4n/j
uniformly) and the j₀-cycle engine. §3–§4 now complete in article form.

**Day2 c25 (15:1x–15:3x):** LaTeX v0.9: the Gevrey proof sketch with
the constant chain, the tail proof (rank-1 trace norm + scale sums +
the exact entry of the strip factor), an expanded assembly + endgame with
Lean footnotes. §2–§5 now in proof form; remaining: the R1–R6 write-up +
the appendix lift. PDF built. The PLAN A item advanced.

**Day2 c26 (15:3x):** LaTeX v1.0 draft: the R1–R6 reduction as its own
section (the averaged-first point in R2 — B² = l² not X — is
the article's methodological core, now in running text). The whole proof narrative
§1–§7 + Part II + the four-wall map in one document. PDF built.

**Day2 c27 (15:3x–16:0x):** Port v0.2: complex characters as
pair blocks (antilinear symmetry, no double counting), the tail's
λ² constant in detail (D₀ ≤ 0.57 l² at λ = 2−δ; T = (log Q)^{2+ε}
suffices for ALL λ < 2 — the certificate is T-agnostic above),
a uniformity ledger for the λ(Q) endgame (the only λ-sensitive input is
P(λ) itself). The B track's v0.2 item done.

**Day2 c28 (16:0x, evening check):** LaTeX: Appendix A (the Cauchy envelope,
the product ramp, the transform decay, the strip, the A.5 inventory with
56/1). The article is now a complete document: proof narrative §1–§7,
the Part II outlook, R1–R6, Lemma D + the four-wall map, appendix,
references. EVENING CHECK: 28 cycles today; PLAN status: the A track essentially
done (remaining: the B/C/D appendix lift if desired), the B track done
(port v0.2), the C track honestly closed at the four-wall map, the D track
has two open numerical tests (the Lavrik aggregate, the Fejér comparison),
E waits for Monday. Repo: 70+ commits.

**Day2 c29 (16:0x–16:3x):** THE FEJÉR VALIDATION (§4q): the Lemma
9 statistic measured directly — (R−1)/(GUE−1) = 0.82 CONSTANT over
α ∈ [1,2]: the pair correlation follows the GUE form exactly (a uniform
edge defect of 18 %), the diagonal form rejected for α ≥ 1.5. Empirical
support for H₂'s saturated F. Two honesty notes: (1) my first
prediction formulas had delta bookkeeping errors — corrected via
Parseval; (2) a TENSION flagged against day 1's λ interpretation (the Gabor moment
matched the taper to 0.1 % — both cannot hold uncorrected; a new
PLAN item to sort out).

**Day2 c30 (16:1x):** The paradox investigation part 1: the moment's
saturation sensitivity COMPUTED (1.8 % at √3 — not negligible) ⟹
the tension is genuine: the λ ratio says continuation (±0.1 %), Fejér
says GUE (diagonal rejected), the same zeros. Three error candidates
ranked (§4q(b)); the resolution requires the F kernel from first
principles + a joint fit. Honestly parked as top-D.

**Day2 c32 (16:1x–16:3x):** THE PARADOX SOLVED via synthetic calibration
(12 CUE + 4 Poisson seeds, s.e. ±0.0006): pred ≠ the GUE prediction
(30σ) — day 1's pred agreement was never F evidence (interpretation retired,
the third honest revision this week). Verdict: the family's F IS
GUE-saturated (the Fejér statistic uncontradicted, the diagonal form rejected).
The draft's "measured window" paragraph rewritten on correct grounds —
H₂'s F input now rests on pure empirics. Lesson engraved: calibrate the
statistic against synthetic known truth FIRST.

---

### Summary — 13/8 the whole day (c1–c32)

32 cycles. The day's arc in four acts:

**Act 1 (morning): The mapping.** The CIS reading showed that §4h's
"unpublished bookkeeping" already exists (§§3–6, the Δ₀ cancellation), and
localized the GRH dependence surgically: the L′/L pole field in
the ALS contour. Byproduct: the RECORD CLASS discovery — Part I's 2/3
lies above the published 56–60.44 % (CIS 2013, Sono 2021), written into
the draft/NOTE/LaTeX/mail draft.

**Act 2 (midday): The leap and the fall.** The reduction idea
(aggregate support λ/2 < 1) looked like a breakthrough; the holes were hunted one at
a time: the H4 CS embedding fell at the pair-correlation wall, density
fell at the power-versus-log wall, the last exit (aggregate Kloosterman)
was locked by the fixed-residue-class requirement. Result: THE FOUR-WALL MAP with
a closed cycle — Lemma D exactly formulated, open beyond current
technology, the map itself a publishable obstruction analysis. The k=1
choke point GO-measured along the way.

**Act 3 (afternoon): The article and the Lean milestone.** LaTeX from skeleton
to a complete document (proofs §2–§5, R1–R6, Lemma D + the map,
Appendix A). COMPOSITE MÖBIUS PROVED in Lean — including
the conductor invariance lemma that is missing from Mathlib — 56 theorems, ONE
deliberate sorry.

**Act 4 (evening): The paradox and the verdict.** The Fejér measurement showed
the GUE form ((R−1)/(GUE−1) = 0.82 constant) — in apparent conflict with
day 1's λ interpretation. The resolution via synthetic CUE calibration
(12 seeds): the pred formula was never an F prediction (30σ away from
the CUE truth) — the day-1 interpretation retired, the verdict is **F is
GUE-saturated at q ≤ 307**, and H₂'s F input now rests on pure empirics.
Three honest revisions in one day (H4, the twin label, pred) — all
documented in real time with lessons.

**The state of play:** PLAN A/B done (article + port), C honestly closed at
the map, D's main tests run (remaining: the Lavrik aggregate as a cure),
E ready for Monday. Lean 56/1. ~80 commits in total.

**13/8 16:50:** Consistency cleanup (the dispersion draft's prediction +
the §4c warning line) + the Lavrik/MS test (§4g:1d): the variance profile is
EXACTLY affine in log E (rms 0.002 — a clean law) but with slope 1.38 ≠ MS's 1;
c20's point coincidence honestly downgraded. Structurally a PASS for
zero new main terms; the constant requires a normalization revision.
The D track is done for this round. PLAN now essentially fully ticked off
except for the long-term items (Lemma D, the Monday mails, the decision points).

**13/8 16:55:** The README Phase 5 interpretation synced with the §4q(d) verdict.
The repo documents are mutually consistent after the day's revision cascade.
Winding down; the next focused task when it appears:
the slope-1.38 normalization (§4g:1d) or Fredrik's direction.

**13/8 17:55:** The slope revision: the normalization chain cleared
(≤ 2 % per step), the 38 % excess remains — a clean-room computation (M* exact per
primitive character) specified and parked (§4g:1e).
The Monday scenarios written (monday-scenarios.md: A1–A3 reply templates,
the B checklist with the PDF attachment warning, C the bounce case); PLAN-HUMAN
points there. Winding down for the evening.

**13/8 19:0x:** THE CLEAN-ROOM COMPUTATION DONE — the MS law confirmed with
coefficient 0.977 (law: 1, i.e. 2.3 % off), B = −0.9, residual ≤ 0.4 %
across five dyadic blocks (§4g:1f). The slope 1.38 was Möbius bias.
The D track: FULL PASS. Bonus: a general character builder (arbitrary
modulus, primitivity test) in the toolbox. The numerical program for
this round is thereby complete — all three main measurements (Fejér-GUE,
the CUE calibration, the MS law) consistent and on an exact footing.

**13/8 20:0x:** Sono §1 + Thm 1.2–1.3 read (§4r): his window is
(log Q)² — the SAME class as ours (comparability strengthened); the family
consists only of even primitive characters; method = CIS's twisted mean square
(the (2.5) class, consistent with the audit); the C(η) table shows
the rapid death of the Levinson margin outside the low-lying zone. The draft's
Context paragraph made precise.

### Summary — 13/8 evening

The evening's tally: (1) THE CLEAN-ROOM COMPUTATION — a general character builder +
exact M* per primitive character: the Montgomery–Soundararajan law
CONFIRMED (coefficient 0.977, B = −0.9, residual ≤ 0.4 %);
the slope-1.38 anomaly was Möbius bias. The whole numerical program now
consistent on an exact footing: Fejér-GUE + CUE calibration + the MS law.
(2) The Monday templates done (monday-scenarios.md, three outcomes).
(3) WORKLOG converted to a continuous chronology (Fredrik's request).
(4) The Sono precision: the record comparison is window-genuine.
Documents/artifact synced throughout.

**13/8 20:2x:** LaTeX v1.1 (Section 9 with the evening's three measurement results).
A fresh-eyes audit of §7–§8: the (★★) core re-derived with the Möbius structure
preserved — the k aggregation carries a μ(j)/j cancellation (δ_e = o(1)) that
the absolute-value computation threw away; it does not save the route (a power is required,
exp(−c√log) is what you get) but it UNIFIES the map: R2/R3/R4 are the same classical
wall ("no unconditional power saving for μ/Λ sums") in three
costumes, R1 is the rank restriction that forces you into them. Lemma D =
a fourth-way reformulation of THAT wall. The §8 coda written.

**13/8 20:3x:** CIS §§7–8 read to the end. An IMPORTANT correction of
the map (8-coda(b)): for structured coefficients the whole
SS* game is a LOG-SAVING game (CIS p. 22 verbatim) — my
R3 power wall was a loss of the CS assembly, not intrinsic.
The hierarchy sharpened: R4 (the pole field in the Lemma 7.2 factorization) is THE
only intrinsic wall; R1 is the funnel; R2/R3 are
detour certificates. A NEW SHARP RESEARCH TARGET: replace ONE named
lemma factorization (Lemma 7.2 for the twisted −L′/L on
the (7.6) contour) — then CIS's published machinery closes Lemma D
with log margins. One substitution, not a new theory.

**13/8 20:4x:** BEDROCK REACHED (§9): for compact Λ weights
NO continuation is needed (a finite polynomial!) — R4's original form
fell as well; the whole assembly goes via MV + a 1/φ-weighted hybrid sieve
and bottoms out in ONE line: (♦♦) an L² power saving for the ψ error over a short
t window at small conductor, with η > 1 − 1/λ. Lemma D ⟺ (♦♦) up
to bookkeeping. The truth has enormous margin (§4p: residual O(1));
the proof is RH-adjacent classical. The entire 11/12 program now rests
on a single classical line — everything else is proved, published or
machine-checked.

**13/8 21:0x:** §9(b): the (♦♦) calibration — a fixed η for all X ⟹
a vertical zero-free strip (quasi-RH); every absolute-value route
for the small-conductor blocks is therefore quasi-RH-hard at every λ > 1. BUT
the necessity is not established: the SIGNED assembly
(the μ(c) split + the δ_e structure) may suppress the small-conductor content
— (R5) "signed block assembly" defined as the program's genuine open
front: prove/disprove that the sign structure handles
the zero fluctuations the way it demonstrably handles the poles (Δ₀).
The well documented completely from top to bottom.

**13/8 21:0x (cont.):** PLAN/memory/article (v1.3) synced with
the (♦♦)/(R5) situation. Next: R5 scoping — write out the small-conductor blocks'
exact coefficient in the signed SS₁ assembly.

**13/8 21:2x:** §10: R5 CLOSED NEGATIVELY at scoping depth (all
unconditional μ/Λ savings are sub-power; the power gap is
information about zeros, not structure) — the obstruction analysis is thereby
COMPLETE with a final verdict. AND the flip side of that verdict is a new theorem:
THE STRIP-CONDITIONAL THEOREM — hypothesis: no L with conductor ≤ Q^{λ−1+δ}
has a zero with β > 1/λ at height ≤ polylog (a thinnable strip, a thin
conductor interval, low heights — far weaker than GRH in all three
parameters); conclusion: H₂(λ) simple+on-the-line. At λ→2: quasi-RH
for the thin family ⟹ 11/12. Compare CLLR: full GRH ⟹ simple only.

**13/8 21:1x:** The final architecture written into the draft's Part II
(the final verdict + the strip-conditional theorem; the old work list marked
historical); article v1.4 with the theorem in the abstract delivered to
Fredrik; artifact republished (strip-theorem); memory up to date.
Next: write up the strip theorem with H5 care (strip-theorem.md).

**13/8 21:2x:** `strip-theorem.md` v0.1 — Theorem S written up with
H5 discipline: hypothesis ZFS(λ,δ,B) (strip β > 1/λ, conductor ≤ Q^{λ−1+δ},
height ≤ polylog), a module-by-module architecture with status (everything
COMPLETE except three bookkeeping items: the exact power computation in
the small-block module, the ĥ admissibility constants, the Δ₀ pole matching
at k > 1). The key mechanism: ZFS converts the length term X into
X^{2/λ−1} (a decaying power for λ > 1). The theorem's asterisk hangs on
three routine items, not on ideas.

**13/8 21:3x:** Theorem S v0.2 — open items 1 and 3 SOLVED with
the pen: (1) the power computation closes exactly at ε_C < ε (a free
parameter; robust via the strip margin Q^{−2λδ″}); (3) structurally: k>1
has no pole in SS₁ (primitivity excludes the principal one) — only k=1,
audited in §4p. The asterisk hangs on ONE routine item (the ĥ constants,
Appendix A class). Theorem S is in practice a finished conditional theorem.

**13/8 21:4x:** THEOREM S COMPLETE (v0.3) — item 2 solved by citation
(the ĥ tests = the same Gevrey ramp as Part I; Appendix A/Lean
verbatim; B > 2 suffices for the truncation). All three items closed
the same evening the theorem was formulated. Status: a finished modular
conditional theorem — a (thinnable) strip for a thin conductor family at low
heights ⟹ H₂(λ) simple+on-the-line; 11/12 as λ → 2. The hypothesis is weaker
than GRH in three directions; the conclusion stronger than CLLR's (on-the-line
included). Remaining: referee + a consolidated article write-up.

**13/8 22:0x:** LEVEL 1 WORK UNDER WAY — CASE (iii) ASSEMBLED IN LEAN:
three new theorems in Lemma44.lean: `ap_inv_sum_split` (the first
class element separated from the q-sparse tail),
`case3_class_eq` (the congruence needle 2n+j ≡ 0 ⟺ j ≡ (q−2)n via
the ZMod bridge) and **`opp_sign_near_pairs_le`** — the whole
Λ assembly: per-pair dominance 4·log(2X)·Λ(n)/j (weight bound +
√ bound + Λ ≤ log), the inner j sum via the split lemma, the j₀ term through
the cycle engine (c = q−2, coprime for odd q), the tail against ψ ≪ X.
Final bound: 4log(2X)[logX(X/q+1)(2+logq) + (1+logX)(log4+4)X/q] —
exactly the X·log³/q form. Six compilation rounds (inv renamings,
the rw-everywhere trap in the √ step, field_simp overreach,
distribution rw). Case (iii) is thereby the FOURTH fully assembled
congruence class — Lemma 4.4 is now completely machine-proved in all
four cases.

**13/8 22:1x:** Level 1 item 2: APPENDIX B ANALYTIC — B.3
upgraded from numerically supported to fully proved: the Binet/Stirling
remainder with explicit constants gives |μ_κ − (2π)⁻¹log(qτ/2π)| ≤ 1/τ²
uniformly in q, κ; the integrals follow with exact error constants
(the dyadic log variance c₂ ≤ 0.039, an absolute constant). The numerics
downgraded to corroboration. GAP-B closed analytically.

**13/8 22:2x:** Level 1: C.1′ written out — the full Lemma 5.4 port
(averaged end effects): the bilinearity moves the average into the
functional, the paper's proof consumes only the envelope + a pointwise
bound, and B̄² ≪ l² from C.1's core bound (a Lean-supported computation) replaces
the fatal per-character B² = X. ℰ₁+ℰ₂ ≪ L³l²·log ⟹ o(1) against L²Tl.
Level 1 status: case (iii) ✓, Appendix B ✓, C.1′ ✓ — remaining: the 2.4/3.1
polish (LaTeX already has them in proof form) + the referee sweep.

**13/8 22:3x:** The 2.4/3.1 sync (the draft sketches now point to the article's
full proofs). LEVEL 1 STANDING after the evening: five of six items
done — case (iii) Lean-complete (59 theorems), Appendix B analytic,
C.1′ (the Lemma 5.4 port), 2.4+3.1 in article proof form. REMAINING: 
the referee sweep of the whole — planned for a FRESH context (tomorrow morning)
for quality's sake; it is the last gate before "a completely written-up
record proof".

### Summary — 13/8 late evening

The second half of the evening, in order: the (♦♦) reduction → the quasi-RH
calibration → the R5 no-go → THEOREM S formulated AND completed
(v0.3, all modules) → the level 1 race: case (iii) assembled in Lean
(Lemma 4.4 complete in all four cases, 59 theorems), Appendix B
closed analytically, C.1′ written out, 2.4/3.1 synced. The project now has:
Part I 5/6 written up against the record claim, Theorem S complete as a
conditional theorem, the obstruction analysis with a final verdict, 59 Lean theorems,
a complete article v1.4. Three honest revisions + two solved paradoxes
within the same 24 hours. Tomorrow: the referee sweep.

**13/8 22:5x:** PARALLEL TRACKS STARTED at Fredrik's question: four
independent referee agents (fresh context = genuinely fresh eyes!) on
§1–2 / §3–5+R / Part II / consistency — solving the last level 1 item
without waiting for the morning. Meanwhile: the Mathlib PR package
prepared (mathlib-pr/: the lemma extracted with PR notes on
generalization and style; awaiting Fredrik's [DECISION]).

**13/8 22:3x–23:0x:** REFEREE C — the evening's most important review:
a CRITICAL finding in the (♦♦) threshold (η = 2−2/λ, not 1−1/λ) and
the calibration (the β > 1−η/2 relation) — two compensating errors;
THEOREM S SURVIVED (the referee verified the algebra + exponents
independently) but §9/9(b) were quantitatively wrong and are now corrected with
an open declaration. The no-go honestly downgraded to a heuristic.
THE POLE IDENTITY at k=1 reopened as open-but-routine (load-bearing,
only measured — v0.3's "ALL RESOLVED" was too quick; v0.4 has a three-valued
ledger). Referees A+D also addressed earlier. Remaining: Referee B
(§3–5+R).

**13/8 23:0x:** REFEREE B — the evening's most serious: a GENUINE HOLE in case
(iv) ("case (i) verbatim" false; the +1 term costs a power of q) COMBINED
with the regime finding X < q at the endgame ⟹ (i)–(iii) empty ⟹ the whole burden
lay on the broken case. REPAIRED in prose+LaTeX (the mn ≥ q−1 weight,
a class lower bound, m̄ cycling/CS; alternatively divisor counting) — a Lean
sharpening queued as top priority. Also: case (iii) rewritten into
the evening's Lean-faithful version (the old LaTeX chain had an inequality
backwards!), the 5/6 certificate correctly formulated, R2 uniformity,
the trace appeal, thresholds. All four referees now addressed;
referee round 2 planned after the repairs. An honest note: without
the hostile review, the record claim would have circulated with a
real hole in its only living case. Parallel review: proven
invaluable.

**13/8 23:1x:** The Lean agent (fresh context) formalized the SHARP
case (iv) on the FIRST compilation: `choice_inv_sum_le`
(generalized fiber cycling with a fiber hypothesis) +
`same_sign_pairs_sum_le_sharp` (a class lower bound inline + CS via
Real.sum_mul_le_sqrt_mul_sqrt) — no lone √X term; an honest
discrepancy note (my draft constant lost a ½ log power, the agent's
correct chain documented). 61 theorems, build green, tally synced.
Referee B's CRITICAL is now repaired ON THE MACHINE SIDE TOO.

**13/8 23:2x:** REFEREE ROUND 2: the repairs HOLD (case
(iv)(a) load-bearing and standing; the regime, 5/6, the (♦♦) threshold, the RH endpoint
— all verified by hand by the reviewer). Four new patchable
defects addressed: the (log qX)³ term in the display + honest
T uniformity, the (b) repair restricted to its regime, A.2 exact Leibniz,
hfib written out in Lean (fib_of_class_choice; 62 theorems) + footnotes.
The review chain: 4 first-round reviewers + 1 Lean agent + 1 second-round reviewer
= 6 fresh eyes in one evening. The article is now genuinely
two-round reviewed.

### Summary — 14/8 night (the review round)

The parallel review (Fredrik's idea) carried out: four hostile
first-round reviewers + a Lean formalizer + second-round verification.
The tally: ONE genuine proof hole found and repaired (case (iv) — the only
living case at the endgame; now repaired in prose, LaTeX AND Lean with
a sharp bound without a lone √X term), a CRITICAL
threshold inconsistency in (♦♦) corrected, a MAJOR Gevrey constant chain
repaired, ~35 other findings addressed. Lean: 62 theorems/1 sorry. All
documents two-round synced. The level 1 referee sweep: CARRIED OUT — with
far better coverage than the plan's single review.

## 2026-08-14

**00:0x:** Night mode. Maintenance: memory + Monday scenarios
updated with the reviewed state.

### Summary — 14/8 morning (the arc 13–14/8)

The most substantial 24 hours so far, in five sentences:

1. **The record-class discovery:** Part I's 2/3 lies above the published
   unconditional records (56 % CIS 2013 → 58.65 % → 60.44 % Sono
   2021, the same window class) — written in everywhere with caveats.
2. **The Part II arc:** the four-wall map → the walls became one (the pole field) →
   the (♦♦) reduction (threshold η > 2−2/λ after the review correction) →
   the quasi-RH verdict → THEOREM S: strip-conditional H₂(λ) simple+on-the-line
   with a hypothesis weaker than GRH in three directions; 11/12 as λ → 2.
3. **The Lean harvest:** composite Möbius (including the conductor invariance
   missing from Mathlib), the case (iii) assembly, the SHARP case (iv)
   (agent-formalized, first compilation), the fiber hypothesis
   written out — **62 theorems, ONE deliberate sorry.**
4. **The review round** (Fredrik's parallel idea, 6 agent eyes): ONE
   GENUINE PROOF HOLE found in case (iv) — the only living case at the
   endgame — and repaired in prose+LaTeX+Lean the same night; a CRITICAL
   threshold error in (♦♦) corrected; ~40 findings in total; the article
   TWO-ROUND REVIEWED.
5. **Level 1 COMPLETE:** the record proof written up, reviewed,
   machine-supported — five days before the Monday mail.

**14/8 07:5x:** Theorem S into the article as its own section (v1.5):
the ZFS definition, the theorem with the standing Gevrey weight hypothesis,
the triple comparison against GRH, the architecture status with an HONEST declaration
of the two outline modules (the SS₁ write-up; the pole identity — "the
single load-bearing item currently supported by measurement").
Fredrik is travelling today; the pole identity + the SS₁ write-up are the next
focused shift when he returns.

**14/8 evening (weekend start):** LEMMA P WRITTEN — the pole identity
promoted from "measured" to "written": the key insight that
the cancellation IS CLLR's own unconditional S_{U₀}/S_{L₀} pairing
(their p. 14, verbatim, no GRH tools in §§3.1–3.4) and that
the k=1 layer is the ENTIRE pole content (primitivity excludes the principal one
for k > 1). The correspondence (P1)–(P4) at H5 level: where the pole lives,
the published cancellation, the twist/weight transport (with
the shift-residue warning), no double counting. Theorem S's ledger: one
outline line left (the SS₁ typesetting).

**14/8 20:1x:** §5 WRITTEN — the block assembly with explicit constants
(the HLSI blocks with an honest loglog factor from 1/φ, dyadic summation,
the small blocks under ZFS with the C₁ = A₀·C_ϱ product and the B exponent
visible, the ε_C < ε closing). **THEOREM S IS FULLY WRITTEN UP** — the ledger
has no OUTLINE lines left. The weekend's first evening: two load-bearing
lines closed in two hours.

**14/8 20:4x:** REFEREE ROUND 3 on Lemma P + §5: the exponent arithmetic
HOLDS but the closure was premature — CRITICAL: the L₀ half of the
cancellation pair is missing from the assembly (two different conductor aggregations
conflated). An honest downgrade WRITTEN → DRAFTED; seven findings
fixed the same evening (GRH scope, the high tail WITH the
B>2 argument carried out, C_HLS, junk, caveats); two genuine work items left:
the entry of the L side (a Lemma 8 substitute via the same HLSI+ZFS pattern —
the ae modules reach the same range) and the shift computation. The third
time the review saves us from a premature declaration of victory.

**14/8 20:2x–21:0x:** THE ENTRY OF THE L SIDE WRITTEN (§5e + P1 revised):
the two-aggregate reformulation (the U side k ≤ 2Q/C via HLSI; the L side
ae ≪ CX/Q with a non-separable weight); the happy range coincidence
— ALL L moduli lie within the ZFS range (no crossover on
the L side) — so CLLR's p.15 factorization + the §5d pointwise bound give
the Lemma 8 substitute; it closes at ε_C < ε/2 (a sharpened free parameter).
An honest comparison noted: GRH gives one power better — ZFS suffices
exactly, as expected for a minimal hypothesis. Remaining from round 3: only
the shift computation (P3) + the C_HLS choice.

**14/8 21:1x:** THE SHIFT COMPUTATION DONE (agent; shift-computation.md):
the cancellation survives the twist POINTWISE — the U₀ main term and
the L₀ residue land on identical Φ̂(½−iτ)Φ̂(½−iτ′)X^{1−i(τ+τ′)} factors
with opposite signs. A genuine trap navigated (the factor-2 symmetrization
is illegal at τ ≠ τ′; an even kernel + a half residue saves it) + a commitment
written in (the saturation residue = the Gabor autocorrelation form — exactly
what (P-mom) expects). §6 item 2 struck; ledger lines → WRITTEN
pending round 4. Remaining: only the C_HLS choice (cosmetic).

**14/8 ~20:30:** ROUND 4: CLOSURE DENIED — but
the shift algebra and the §5e form VERIFIED line by line against CLLR. The big
finding (F1 MAJOR): CLLR's Lemma 5 is itself of RH strength — our
"unconditional pole story" was wrong; ZFS is already consumed by the
pole evaluation itself. Repaired immediately: (P2′) Lemma 5′ under
ZFS(k=1) (error X^{1/λ−1/2}·polylog, the budget closes, ε′ subordinated).
F2: the ae arithmetic corrected (δ > 2ε_C). F6: the port's Remark (i) amended
(autocorrelation + X phase). Editorially cleaned up; strip-theorem → v0.5.
Round 5 (a narrow confirmation of the F1 repair) launched.

**14/8 ~20:40:** ROUND 5: the repairs mathematically VERIFIED
((P2′) substance, the F2 chain, F6). Two propagation slips (stale
"unconditional" lines in §2 + the port's Remark (ii)) + M1/M2 hygiene —
all fixed immediately per the reviewer's conditional grant.

### Summary: THEOREM S WRITE-UP COMPLETE (after 5 rounds)
Strip-theorem v0.5: Lemma P + (P2′) + §5 + §5e + the shift computation,
all reviewed in five hostile rounds. The only open item: the C_HLS choice
(cosmetic). The process caught in total: a proof hole (case iv),
a compensating error pair ((♦♦)), a missing L side, an illegal factor-2
symmetrization, a mislabelled conditionality (Lemma 5 is of RH strength).
Next: sync the article's Theorem S section + rebuild the PDF.

**14/8 ~20:45:** The article synced with the v0.5 state (three stale F1
places corrected; the status paragraph rewritten: five review rounds,
Lemma P + the shift computation + ε_C < ε/2, δ > 2ε_C; the only open item
C_HLS). PDF rebuilt (170 KB). PLAN checkboxes updated.

**14/8 ~21:00:** C_HLS SOLVED (agent; chls-resolution.md): the literature
only gives ≪ (IK 7.17, Gallagher Thm 1), so the constant was DERIVED from
scratch — Gallagher window smoothing (Fejér, h = 1/(5T₀), numerically
optimized ~15.7) + the sharp Selberg/MV additive sieve (constant exactly
1) ⟹ **C_HLS = 16**. Downstream 16/32/4 → 128/256/32; no exponent
moves. (5b)/(5c) rewritten, §6/§7a updated, the article synced +
the PDF rebuilt. **ZERO open lines in the Theorem S ledger.**

**14/8 ~21:20:** The C_HLS derivation VERIFIED by a separate reviewer
(all the numbers recomputed; the sharp Selberg form δ⁻¹+N−1 identified
as load-bearing — the +N form would have failed for K ≤ 14). Trivia fixed,
a verification stamp in chls-resolution.md.

### Summary: THEOREM S READY FOR CIRCULATION
Five review rounds + two separate verification passes
(the shift computation, C_HLS). Zero open lines. The article (v0.5-synced)
+ the PDF built. The weekend goal reached with two days to spare. Next front:
the Fejér amplitude deficit 0.82 and larger numerics.

**14/8 ~22:00:** THE FEJÉR RIDDLE SOLVED (agent; fejer-deficit-analysis.md
+ fejer_deficit_calc.py + new zero data q=503/701): the "constant 0.82"
[tr.] was a POOLING ARTIFACT in fejer_check.py. The truth: (a) a mechanical
window/kernel deficit of 4.6 % (the Fejér tail's 1/x² against the truncation
window; CUE-MC 0.954 ± 0.001, α-independent — not 18 %); (b) a genuine
arithmetic finite-conductor term ≈ −κ/ℓ which DRIVES it: per q 0.67 → 0.86
across q = 29 → 701 (4.7σ). At α = 1 the exact Λ² diagonal
prediction 0.856 hits the measurement 0.859 within 1σ; q = 503/701 were predicted
BEFORE the data generation and fell in exactly (0.851/0.860). The GUE verdict stands
strengthened. CORRECTION: the c29 interpretation "a uniform edge defect of 18 %"
[tr.] is superseded — the edge part is 4.6 %, the rest arithmetic that drifts away.
The article + the draft updated; the PDF rebuilt.

**14/8 ~22:45:** THE q = 1009 EXTENSION DONE (a pre-registered prediction
saved as JSON BEFORE the data generation; 1007 characters, 22.5 min,
census-clean). Outcome: (i) the prediction hits in the diagonal regime
(α = 1.25: 0.868 predicted vs 0.870 ± 0.006) but the measurement PLATEAUS
at ~0.867 for α ≥ 1.5 where the diagonal formula keeps falling — the
off-diagonal cancellation of §2c confirmed. (ii) The drift extended:
0.67 → 0.86 → 0.87–0.89. (iii) A REFIT (49 moduli): the q → ∞ intercept
1.04–1.09 ± 0.02 — THE KERNEL CEILING 0.954 DOES NOT SURVIVE (≥ 4σ above;
Δχ² 33–44). The asymptote is FULL GUE saturation (ratio → 1): the mechanical
deficit dies on its own like ln L/L because the window length in mean
spacings grows with log q. The 2–4σ excess over 1 flags
the one-term 1/ℓ model as too rigid. The next discriminating step:
a wider t window at fixed q (not larger q).

**14/8 ~23:15:** AN EXTERNAL CRITICAL READING received (Fredrik;
archived in external-review/). High quality — the right sources, the right
risk picture. An action package applied: (1) the Sono comparability caveat
worked into the article + draft + Monday template ("not directly
comparable percentages" [translated from Swedish] — conductor averaging vs a fixed prime modulus);
(2) the Lean formulation adopted verbatim in \thanks; (3)
proof-audit.md created (claim/depends/failure-mode/machine/human/
status per critical step); (4) a RED ZONE 1 pass launched (the bilinearity
question verbatim); (5) a λ(q) error-term table added in the article's
assembly section; (6) Gevrey = infrastructure framing in the intro;
PLAN-HUMAN: three new decision points (the article split, authorship,
a specialist attack). The PDF rebuilt.

**14/8 ~23:35:** THE BRIDGE COROLLARY written (Fredrik's GO): the per-q
uniformity (an explicit q-free constant, the endgame table) ⟹
a W-averaged 2/3 over PRIME CONDUCTORS q ≍ Q + an unweighted version
(the √Q tail trivial). Corollary + proof + a "what it does and does
not say" remark in the article (PDF 179 KB); draft + proof-audit (a new
line C4, 🟡 unreviewed). The framing: "first in the category, a contact point
with the CIS/Sono normalization" [tr.] — not "a record in theirs" [tr.].

**14/8 ~23:30:** RED ZONE 1 CLEAR (a dedicated pass, the external reading's
question verbatim): the averaging-before-estimating chain is SOUND — no
hidden per-character bounds, no misplaced absolute values, no
illegitimate interchange. Four exposition defects in the tex/draft (2 MEDIUM
+ 2 LOW) — all repaired + the PDF rebuilt. proof-audit C1 → 🟢.
In addition: THE BRIDGE COROLLARY is in (article + draft + audit C4) and
the article-split recommendation given (awaiting Fredrik's GO).

**14/8 ~23:50:** THE AUTHORSHIP CHANGED (Fredrik's decision, external
reading §9): \author = Fredrik Prüzelius; \thanks points to a new
section "AI-assisted methodology and provenance" — what Claude
produced, what the author decided/is responsible for, the
adversarial internal review (with the real errors as
examples: the case (iv) hole, the threshold pair, the conditionality
misattribution), the proof-audit pointer, and the honest
validation model ("promising draft until it has survived expert
human attack"). The PDF rebuilt. The PLAN-HUMAN item ticked off.

**15/8 00:19:** THE BRIDGE COROLLARY REVIEWED (Opus, hostile):
"BRIDGE VERIFIED (with fixes listed)" — the aggregation airtight but
10 findings, all applied: the most important was my own Q^{3/2} figure
(wrong; the correct one is Q^{1+o(1)} — internally INCONSISTENT with the total as
written, the classic "family size never counted" signal [tr.]), plus
the q₀ threshold, making the weight explicit W(q/Q)(q−2) (= the CIS convention!),
the window declaration and the draft's distinct/simple confusion. Two
FOR-ESCALATION items for Fable after Monday (T-interval robustness;
the CIS window convention) — noted in proof-audit C4. The PDF rebuilt.
The Opus policy appears to work excellently at this level.

**15/8 00:31:** THE V2 REVIEW read (archived in
external-review/). It reviews our updated manuscript: "clearly
better... a serious proof candidate" [translated from Swedish]; it praises the abstract, the bridge,
the R1/R2 accounting, the error-term table, the methodology section and
the error history. CRITICALLY EVALUATED (we decide): APPLIED
item 2 (the bridge formulation → "closest raw-count analogue"), 9
(Theorem* → Theorem 1.1 + a status note; the asterisk could be read as
conditionality), 10 ("addresses" instead of "closed"), the principle in 11
(an inlining item in PLAN + a sentence in the methodology section), 14–15
(THE REVIEW PACKAGE 5–7 pages — an Opus agent is building it now, with the five
expert questions). DECLINED: item 8 (the Part II split — Fredrik's
deferred decision stands). The PDF rebuilt.

**15/8 00:34:** THE LITERATURE SEARCH DONE (Opus, 209 lines,
literature-fixed-modulus.md): "FIRST IN THE FIXED-MODULUS CATEGORY" [tr.]
FALSIFIED — Dickinson (Mathematika 2024) has 38.2 % simple+on-the-line
at ONE modulus (uniform in q!), Wu 2019 40.74 % per individual χ,
Bauer 2000, Hilano in the 1970s. BUT: they all require T ≫ q^ε or more;
the polylog window is reached only with conductor averaging — the hypothesis classes are
mutually exclusive, and the cell FIXED MODULUS + POLYLOG is genuinely
unoccupied (the only attempt, Ji 2026, withdrawn). THE CLAIM
RESCALED in the article (a new § Relation to prior work with a master table +
8 new references including Hughes–Rudnick, which is exactly our family),
the draft, the Monday template, proof-audit C3 (with an honest failure-mode
note: the line was wrong as it stood). This is precisely why one runs
falsification searches BEFORE a Monday mail.

**15/8 00:39:** THE REVIEW PACKAGE DONE (Opus; 8 pages,
builds cleanly): the exact Theorem 1.1 + the bridge, an architecture page, Lemma 2.2,
Lemma 3.4 with case (iv) in full + an honest counterexample history,
R1/R2 verbatim, the uniformity table, an exact source-dependency list
(imported/ported/replaced), five expert questions. Synced with the night's
prior-work situation (the Dickinson passage added). THREE SIDE FINDINGS: (1) LEMMA
2.2 HAS NO PROOF anywhere in the project — only a statement + a sketch; a TODO
marked in the package, a PRIORITY item in PLAN (port from the source's Lemma 3.2
+ Prop 4.4(ii)); (2) A POSSIBLE CIRCULARITY R2 ↔ L3.4 ↔ R5 — a new line
C5 🔴 FOR-ESCALATION in proof-audit; (3) the endgame has no fallback:
the case (iv) repair (a) is the only route at λ(q) — which sharpens
expert question 3. Numbering check: the bridge is Corollary 1.1.

**15/8 01:30:** THE V3 REVIEW (of the review package; archived)
read and evaluated. APPLIED: the time promise struck ("compact
first-pass audit package"), the provenance formulation made robust ("no
new mathematical claims..."), question 1 sharpened (not "does the porting exist?"
but "does the Gevrey tail introduce NEW q dependence?" [tr.]), the questions
reprioritized (the R2 circle first, mn ≡ ±1 second with a "fatal, not
cosmetic" marking). IN PROGRESS (Opus agent): (1) VERIFICATION of v3's
claimed Remark 7.2(iii) in the source article — it is NOT cited until
verified against the PDF; if genuine it is a requirements-specification finding
("the source paper itself points out our extension including the Gevrey obstacle" [tr.]);
(2) A DRAFT of the freestanding family second-moment lemma that breaks
the R2 circle (only orthogonality + diagonal + X < q/2; v3's suggestion —
marked as INFERENCE there, must be proved). DECLINED: nothing — v3
was on target throughout. The package rebuilt (8 pages).

**15/8 01:46:** A BIG CONVERGENCE NIGHT: (1) REMARK 7.2(iii)
VERIFIED VERBATIM in the source PDF (pp. 22–23) — the source paper points
out exactly our extension itself ("one expects an averaged form of
Theorem E with proportion 2/3 ... but this requires a different
(Gevrey-class) taper ... and is not carried out here") — now cited
verbatim in the article's § Relation to prior work ("The present draft
is the execution of that remark"). (2) THE R2 CIRCLE BROKEN IN DRAFT:
Lemma F (freestanding-l2-lemma.md; the agent's version stronger than
the external package's A.1) — the exact identity verified numerically,
the (Re S)² trick eliminates the mn ≡ ±1 class entirely, B̄² ≤ 0.148ℓ²,
τ-uniform; inserted as Appendix A in the review package with an honest
limitation (the Lemma 5.4 matching remains = C.1′'s "fix after
review"). (3) THE NUMBERING DRIFT REPAIRED: the prior-work insertion
shifted the article's §§ (the zero side §2→§3 etc.) — the article's three
hard-coded \S2--\S5 corrected to \S3--\S6, the review package's 43
Article references renumbered + a "Note on numbering". (4) The threshold
quantified: X < q/2 requires log q > (2+ε₀)(loglog q)² — q₀ depends
genuinely on ε₀ (my prompt's X < q^λ < q/2 chain was wrong in the first
step, the agent caught it). (5) Q1 rewritten to "R2 after the
decoupling". proof-audit C5: 🔴 → 🟡. Both PDFs rebuilt.
review_package_v2.pdf (external) archived — its A.1 core identity
independently verified before adoption.

**15/8 09:28:** THE WIDE-WINDOW DISCRIMINATOR DONE (Opus
finished where the Fable agent had stopped after the data generation;
the pre-registration JSON recovered, stamped 3 min BEFORE the data —
the credit genuine). q = 151, three windows (18,47)/(18,76)/(18,134),
23,635 zeros, census-clean. VERDICT: THE PURELY MECHANICAL L MODEL
DIES (the CUE-MC baseline through an identical pipeline demonstrably climbs
0.946 → 0.978 when L is quadrupled — the real data does not follow;
−10σ…−19σ), THE RIGID 1/ℓ MODEL SURVIVES (all 9 levels ≤ 2.7σ,
all 6 increments ≤ 1.1σ). INTERPRETATION: the ratio is governed by ℓ ALONE —
(18,134) at q = 151 has ℓ = 7.54 ≈ ℓ for q ≈ 360 in the standard
window, and MEASURES like q ≈ 360; an L growth of 4.5× leaves no trace of
its own. The q = 1009 extrapolation towards 1 stands, but its stated
MECHANISM ("the mechanical part dies like ln L/L" [tr.]) is dead — the additivity
mech(L) + arith(ℓ) disproved. The next step queued: a t-weighted δ_D
(the density varies by 33 % across the wide window).

**15/8 10:17:** FULL ENGLISH TRANSLATION of the repo
completed (three parallel Opus agents; WORKLOG entry counts 116/116,
headings 49/49, backticked identifiers byte-identical; gevrey's
English half spliced byte-identical; checkbox states verified
55[x]/23[ ] in PLAN). Decimal separators normalized to points (85
instances), broken \S-ref in the review package fixed (sec:R),
the two last Swedish stragglers resolved (C5 quote re-quoted in
English; the literature file's historical Swedish quote kept with
translation). PLAN groomed per the new add-then-tick discipline
(three boxes ticked with pointers, a Done 14–15/8 audit block and
the process rule added). Repo language policy: everything committed
is English from now on; conversation stays Swedish. Package: 9 pp
accepted (Appendix A earns its page).

**15/8 10:46:** OPUS BATCH OF FOUR COMPLETE (all boxes
added before launch per the process rule; two lost ticks restored
after a concurrent-write race). (1) t-WEIGHTED δ_D: hypothesis
REFUTED — the density swing compresses to a 1.10% Jensen shift in
⟨ℓ⟩; the one-ℓ-per-character suspect is exonerated; new lead: the
two mechanical models disagree by 0.026 at (18,134) — box added.
(2) LEMMA 3.2 PROOF INLINED in the article (faithful 4-step port
from source pp. 9–13, per-character adaptations flagged; the review
package's one TODO resolved; also fixed the package's wrong source
citation "Lemma 4.2" → 3.2). (3) CASE (iv) STRESS TEST: repair (a)
HOLDS with zero violations (the small-r(m) mechanism is blocked by
the identity m·r(m) ≥ q−1); findings D1 (weight declaration wrong —
same-sign, FIXED in article+package), D2 (Lean lemma √log X weaker
than prose — box added), D3 (m ≠ n qualifier, FIXED); explicit
8π/log q rate added in place of bare o(Tl). (4) CONSISTENCY CHECKER
built (validated against PDF numbering + drift simulation 5→84),
found 5 MORE stale §-references in the package (all fixed) and
immediately caught my own new drift (package lemma 4.4 lagging the
article — synced). CIS WINDOW CONVENTION SETTLED by reading
arXiv:1105.1177: COMMON window, one T for the family — one Fable
escalation de-escalated, and the remaining T-range-robustness item
sharpened. Checker now: PASS (0 failures). Both PDFs rebuilt.

**15/8 11:08:** LEAN BATCH LANDED: 62 → 70 theorems, still
exactly one intentional sorry, full chain builds (8705 jobs). (A)
The R2 DECOUPLING IDENTITY IS MACHINE-PROVED (DecouplingLemma.lean:
sum_nonprincipal_normSq exact identity, decoupling_identity averaged
form, decoupling_le inequality) — the review package's Appendix A
now cites the Lean verification. (B) D2 SHARPENED: new Mertens bound
vonMangoldt_div_self_sum_le (the project's first), Λ²/m-sum lemma,
and same_sign_pairs_sum_le_sharper — the √(1+log X) factor is gone,
certified rate now 1/log q matching the article's prose (old
theorem kept verbatim: it is sharper for X ≤ 17 — honest gap notes
in the docstring). Root module now imports PartII so plain lake
build covers the whole library. Theorem-count citations updated
62 → 70 across article/README/draft/audit. Consistency checker:
PASS both before and after.

**15/8 11:51:** KURLBERG OUTREACH DRAFTED (Fredrik's idea;
address verified via the KTH profile). Swedish email in
Gmail drafts (r-5947415834510829837) with review-package.pdf
attached directly (the local gmail-pse MCP supports attachments,
unlike the claude.ai connector — no manual attach step needed).
Tone: honest amateur-outsider + full AI transparency + the five
attack questions; the ask is "try to break it, both outcomes
valuable". Decision entry added to PLAN-HUMAN. NOT SENT — Fredrik
decides, per the standing draft-only rule.

**15/8 11:57:** Kurlberg draft revised per Fredrik: the ask is advice
on how to take the work forward. Same draft ID, attachment intact.

**15/8 12:23:** KURLBERG EMAIL SENT by Fredrik — the
project's first contact with an expert who can actually judge it
(Goldston/Suriajaya were mailed 11/8 but have not replied yet).
Final letter: honest-outsider framing, the AI-wrote-this-and-I-
cannot-judge-it disclaimer as the letter's own point, five attack
questions via the attached review package, ask = guidance not work.
Reply protocol added to monday-scenarios (A2 rule: if he finds an
error — verify and fix BEFORE replying).

**15/8 (Opus batch):** MATHLIB PR CANCELLED — the lemma was never
missing. Task was to bring `mathlib-pr/` to submittable state; step one,
checking against current Mathlib, ended the task. `conductor_changeLevel`
has been upstream since **8 June 2026** (mathlib4#38339, Xavier Roblot),
in `Mathlib/NumberTheory/DirichletCharacter/Basic.lean` directly after
`mem_conductorSet_iff_conductor_dvd` — the exact file *and* insertion
point our PR notes had named as the target. It is stated more generally
than ours: no primitivity hypothesis, and already over an arbitrary
`[CommMonoidWithZero R]`, which is the generalization our notes listed as
work to be done. It was sitting in our own pinned Mathlib
(v4.33.0-rc2, snapshot 51e6992) the whole time — the 13/8 "missing from
Mathlib" find was a false positive from searching only for the
hypothesis-decorated name `conductor_changeLevel_of_isPrimitive` rather
than the general `conductor_changeLevel`.

Our 20-line proof is the one-liner `rw [conductor_changeLevel, hψ]`
(`IsPrimitive` unfolds to `ψ.conductor = c`); verified to compile with
`lake env lean` against the project's own Mathlib. No PR description was
written — there is no PR. `mathlib-pr/` marked OBSOLETE with the full
provenance; the false claim retracted in PLAN.md, PLAN-HUMAN.md,
`family-theorem-draft.md`, `latex/family-theorem.tex` (A.5 — it was in
the PDF mailed to Kurlberg) and the `FamilyTheorem.lean` docstring. The
earlier WORKLOG entries below/above stand as written for the record; this
entry supersedes their Mathlib claim. The Lean proof itself was left
untouched: correct, builds green, no reason to churn a verified file.

---

## Appendix: phase index (moved verbatim from README.md, 15/8)

Moved here 15/8 when `README.md` was rewritten as a front door for an
external reader. Nothing below is deleted or edited: this is the
chronological phase breakdown exactly as the README carried it, kept for
audit. The README now carries a role-organized file map instead; the
per-phase narrative lives here.

### Phase 1 — the ζ scripts (2026-08-11, one Claude Code session)

Numerical exploration of the source paper *"More than two thirds of the
zeros of the Riemann zeta function lie on the critical line"* (Anthropic,
2026-08-10, `claude-2026-more-than-two-thirds.pdf`), which unconditionally
raised the proportion of zeros on the critical line from 41.6 % to 67.25 %.
Requires `numpy` (plus `scipy` for `zeta_sdp2.py`).

| Script | What it does | Key result |
| --- | --- | --- |
| `zeta_gram.py` | Builds the paper's Gram matrix G (435×435, window I=[600.1200]) in two independent ways: from the actual zeros, and from the prime side of Weil's explicit formula (prime powers ≤ 95 + Γ′/Γ + pole term). | The two sides agree to **5.7·10⁻¹⁰** (the paper: 1.1·10⁻⁸). N(I)=472 = the paper's value. |
| `zeta_synth.py` | The inertia certificates (Prop 4.1/4.4) on real and synthetic configurations: zeros paired off the line at various depths. | The rank–trace certificate certifies 189/510 simple-on-line from genuine data; pairing at depth 10⁻⁴ crashes the certificate to −977. Never over-certifies. |
| `zeta_windows.py` | (1) Collapse test: a stacked multi-window system ≡ a single window with v_eff = Σψᵢ² — the multi-window route gives nothing new for the (tr, ‖·‖²_F) reading. (2) Certificate vs T. (3) Moment probe at low height. | Stack and eff certificates identical (188.41), agreeing to ~3·10⁻⁷. |
| `zeta_high.py` | The interior certificate with fixed ramp width w=1, flat vs Montgomery–Taylor, T=600 up to height 1.4·10²¹ (the Odlyzko tables at zero no. 10¹², 10²¹, 10²²). | cert/N climbs 0.41 → 0.66; **MT overtakes flat at height 10¹²** and the lead reaches +0.0044 at 10²² (asymptote +0.0058) — the Theorem D difference visible in the raw data. |
| `zeta_sdp2.py` | LP for the CGdL20 regime (F(α)≥0 outside [−1.1]): minimize R[r] = r̂(0)+∫\|α\|r̂ subject to r(0)=1, r̂≤0 outside [−1.1], + optional strip positivity Re r(x+id)≥0. | Validation: R(A=1)=1.3272 (=MT), R(A=3)=1.3207 (=CGdL20's 0.6793). New: R(A=1.2)=1.3252 — 45 % of the gain within the Huxley support. The strip gain dies at d₁≈0.065; the intermediate region δ̂∈(0.07,~1) is not covered by density theorems (e^(−4.8πδ̂)) ⇒ **the termwise route is quantitatively closed unconditionally**. Open door: an inertia hybrid. |
| `zeta_moments.py` | The HL* probe: R_k = tr(G̃^k)/(d·l^k), k=1..4, at heights 4000, 10¹², 10²¹, 10²² against the sine kernel's m_k(1) = 1, 4/3, 2, 13/4. R₃, R₄ are unconditionally unknown (Hardy–Littlewood strength). | k=1.2 match the taper theory to 4 decimals at 10²¹⁺ (calibration). 1/L-extrapolated: R₃→1.95 (target 2), R₄→3.16 (target 13/4=3.25) — empirical support for the HL* input that would give 72.2 % simple-on-line. |

### Phase 2: the note and the family program (2026-08-11, later the same day)

| File | What |
| --- | --- |
| `NOTE.md` | Research note (in English) summarizing all results with jackknife error bars. Published as an artifact. |
| `zeta_errorbars.py` | Block jackknife for the certificates (MT−flat = +0.0044 ± 0.0002 at 10²²) and for the moments. |
| `zeta_sdp2.py` + fine-tuning | The strip-positivity LP; break point d₁* ≈ 0.06. |
| `gevrey_decay.py` | Transform decay of the Gevrey-2 ramp: e^(3.0 − 1.30√β), R² = 0.993. The C³ ramp: power law β⁻³ (for contrast). |
| `gevrey-family.md` | Theory scaffold for a family-averaged Theorem E (the paper's Remark 7.2(iii)) with explicit arithmetic and a gap list. |
| `dirichlet_family.py` | The family lab at q = 19: zeros of all 17 non-principal L(s,χ) via the Hurwitz zeta function; the per-χ Weil identity verified to a median of 5.3·10⁻⁶; the orthogonality collapse (rms 0.77 → 0.045) measured. Log: `dirichlet_family.log`, zeros: `data/dirichlet_q19.npz`. |
| `dirichlet_sweep.py` | The q sweep 19/43/101/163 with a vectorized Euler–Maclaurin–Hurwitz in pure numpy (1.5·10⁻¹³ against mpmath, the whole q=163 family in 40 s). Per-χ Weil 4·10⁻⁷; collapse ~ 1/(q−2) when the n≡1 sum is empty, otherwise exactly the single term (the prime 653 at q=163). Log: `dirichlet_sweep.log`. |
| Lemma G1 | In `gevrey-family.md`: the family off-diagonal needs no Montgomery–Vaughan — elementary counting + the endgame λ(q) = 1 − 1/loglog q gives 2/3 − O(1/loglog q). |
| The G2 port | In `gevrey-family.md` §2(c): the Gevrey version of Prop 4.2 with the strip factor X^(1/2) — gives D₀ ≍ (log q)²/27 and T = (log q)^(2+ε), in exact agreement with the paper's Remark 7.2(iii). (This corrected our earlier (loglog q)² overestimate.) |
| `tail_demo.py` | Tail demo: the C³ tail ~ D₀⁻⁶ vs Gevrey ~ e^(−2c√D₀) over four decades; break point D₀ ≈ 50, factor 7 400 at D₀ = 160. |

*(Note added 15/8 during the README rewrite: the log cited in the
`dirichlet_sweep.py` row above is the PRE-FIX run — its per-χ Weil column
reads ~0.6, not 4·10⁻⁷. The 4·10⁻⁷ figure comes from the windowed rerun,
`dirichlet_sweep_windowed.log`. The stale log has been moved to
`attic/dirichlet_sweep.log`; see `attic/README.md`.)*

### Phase 3: the formal draft

`family-theorem-draft.md` — "Theorem* (family-averaged Theorem E)" in theorem/lemma/proof form:
the zero side (Lemma 2.1–2.5 with the Gevrey tail), the averaged trace (Lemma 3.1),
the averaged second moment (Lemma 4.1–4.6, including the complete proof of
counting lemma 4.4 — where the case m ≡ −n (mod q) has near-diagonal pairs around kq/2
that are handled without a T cap (the formalization showed the split to be unnecessary)), assembly (§5), a numerical verification table (§6) and a
declared gap list [GAP-A..C] (§7). Published as its own artifact.

### Phase 4: all three tracks (the evening of 2026-08-11)

| Item | What |
| --- | --- |
| `dirichlet_composite.py` | Composite conductor q = 45: 12 primitive χ via CRT, per-χ Weil 4·10⁻⁷, the Möbius collapse 24·1₄₅−8·1₁₅−6·1₉+2·1₃ exact to 3·10⁻¹⁶. Appendix D of the draft. |
| `lean/ZetaGap/` | Lean 4 + Mathlib project, after the night session 11–12/8: **36 theorems in four files** (CauchyEnvelope = the Appendix A core; Lemma44 = all four congruence engines + lemma44_total; Lemma42 = orthogonality full/pair/parity; FamilyTheorem = spec + Hfun endgame + prime-q Möbius). 34 fully proved, 2 deliberate spec sorries (the main theorem, composite Möbius). Build: `cd lean/ZetaGap && lake build ZetaGap.FamilyTheorem` |
| `gevrey_constants.py` | Exact P_k recursion: the Cauchy bound (k!)²9ᵏ holds with a margin of ≥16× for k ≤ 16. |
| Follow-up | Gmail draft r-5793595380278651071 (to be sent ~18/8 if there is silence); cloud routine trig_01PFUMn1otabAYTBU6NBBjte checks the inbox and sends a reminder Mon 18/8 09:00. |

### Phase 5: Part II — the family window at support 2 and the 11/12 target (the day session 2026-08-12)

| Item | What |
| --- | --- |
| `dirichlet_lambda.py` | The λ experiment: the family's second moment ‖Ĝ‖²/N measured at λ = 1.0 … 1.73 ≈ √3 over 38 prime conductors ≤ 307 (zeros cached in `data/zeros_fam_q*.npz`). The ratio diagnostic follows the Montgomery form to 0.1 % at √3 (`lambda_run1.log`, `lambda_run2.log`). Interpretation (DEFINITIVELY revised 13/8, see gevrey-family §4q(d): the pred column is not an F prediction — synthetic CUE calibration, 30σ; the verdict is that the family's pair correlation IS GUE-saturated, measured with the Fejér statistic, (R−1)/(GUE−1) = 0.82 constant). |
| CLLR reading | Chandee–Lee–Liu–Radziwiłł (arXiv:1211.6725): on GRH, 11/12 of primitive Dirichlet zeros are simple, via the asymptotic large sieve. Full GRH audit: six sites of use — three zero-side (replaced by the paper's inertia technique), three prime-side (Lemmas 4/7/8; these require unconditional ALS bookkeeping). Map in `gevrey-family.md` §4c. |
| The 11/12 consistency | The rank–trace certificate fed with the GUE F at support 2 gives exactly 2 − 13/12 = 11/12 = CLLR's number. Lean-verified: `certificate_support_two`, with both integrals as genuine interval integrals (`FamilyTheorem.lean`). |
| `lean/ZetaGap/ZetaGap/PartII.lean` | The counting core of the family averaging: the 2^ω(q) bound, ω(q) ≤ log₂q, congruence characterization, moduli counting. Total after the day session: **43 theorems, 2 deliberate spec sorries.** |
| Draft v0.4 | New section "Part II (outlook)" in `family-theorem-draft.md`: the goal is **unconditionally ≥ 11/12 − ε of the family's low zeros simple + on the critical line** — beyond the ζ method's ceiling of 0.68 and beyond CLLR themselves (they get simplicity; the on-the-line half is the inertia bonus). |

**Evening cycles of the day session (c16–c18):** the GRH map of the Özlük route via CLLR §5–6 (`gevrey-family.md` §4f — the ladder 86.9 % → 91.67 % → our unconditional target), the M(q) identity machine-verified (`mq_check.py`, rel. diff ≤ 3·10⁻¹²), and the dispersion sketch for the E terms with the large sieve's crossing point E₀ = Q^{(α−1)/2}√C and the Siegel–Walfisz wall at small d (§4g).

### Phase 6: the inertia port and the modular theorem (night session 2, 12–13/8)

| Item | What |
| --- | --- |
| `part2-inertia-port.md` | The modularized Part II theorem: under ONE named prime-side hypothesis P(λ), the average proportion simple+on-line ≥ H₂(λ) − o(1) holds unconditionally (no GRH), with closed form **H₂(λ) = 1 − 1/(3λ²)** — exactly the Özlük/CLLR Lemma 9 function, now obtained from Sylvester inertia instead of Fejér positivity. Zero side complete (ports from Phase 3 §2, λ² constant in the tail). Endpoints 2/3 and 11/12. |
| Lean | +7 theorems during the night: mF_integral_left/right, certificate_closed_form/one/two/mono, family_mean_square_counting (the α ≤ 1 core: orthogonality + Cauchy–Schwarz + ap_count_le). **Total 54 theorems, 2 spec sorries, build green.** |
| `latex/family-theorem.tex` | amsart skeleton of Part I + the Part II outlook (PDF built with Tectonic). |
| `gevrey-family.md` §4h | The dualization below E₀: Route A (Lavrik — log gain + main-term evaluation), Route B (per-block Kloosterman — structurally insufficient, reach E^{2−δ} < X), and the synthesis: joint (c,d) dispersion at effective modulus cd ≍ Q, where X < Q^{2−δ} = exactly the ALS reach. Items (i)–(iv); (ii), the weight bookkeeping, is the unpublished core. |

**Lean status as the README carried it (15/8): 70 theorems, ONE deliberate spec sorry (the main theorem); Lemma 4.4 machine-proved in all four cases — case (iv) in SHARP form, now also with the sharper 1/log q rate (same_sign_pairs_sum_le_sharper via the new Mertens bound); the R2 decoupling identity machine-proved (DecouplingLemma.lean: decoupling_identity, decoupling_le).**

### Phase 7: the dispersion frontier — Lemma D and the four-wall map (day 13/8)

| Item | What |
| --- | --- |
| The record class | Part I's 2/3 lies ABOVE the published unconditional records for simple+on-line in Dirichlet families: 56 % (CIS 2013), 60.44 % (Sono 2021). The ladder written into the draft, NOTE, the LaTeX abstract and the mail draft. |
| `part2-dispersion-draft.md` | Lemma D — the only remaining open statement for an unconditional 11/12. Complete CLLR↔CIS ledger (τ-twist + Δ₀ + Prop 5.1 closed), the GRH dependence localized to the L′/L pole field in the ALS contour. |
| `k1_choke.py` | The H7 measurement: the danger at the k=1 choke point was the PNT main term (subtracted exactly); residual O(1), growing margin — GO. |
| The four-wall map | §7–§8: every known route fails at an exactly identified wall (crossover/density/pair correlation/pole field), and these walls form a closed cycle; the last exit (aggregate Kloosterman) is locked by the fixed-residue-class requirement. Lemma D is open beyond current technology — the map itself is a publishable obstruction analysis. |

### Reading guide to the source paper (moved from README 15/8)

- §1.4 the three legs of the argument: (Z) signature/rank, (P) the prime side, (L) linear algebra
- Remark 1.1 + §7.5: the ceiling of the method (0.68185) and why λ ≤ 1 is essential
- §7.1: the Montgomery–Taylor window is optimal — and covers (via the collapse above)
  every stacked multi-window system as well
- Appendix C: how the result was found (agent E2, "the accident")

**15/8 13:27:** SATURDAY WAVE COMPLETE (Opus batch 2 + the
resumed mechanics agent; one API-death resumed via SendMessage with
context intact). (1) MATHLIB PR OBSOLETE: conductor_changeLevel has
been upstream since June (mathlib4#38339, MORE general) — our 13/8
"missing" find was a grep false positive; claim retracted across
article/draft/PLAN/Lean docstring; Fredrik's decision item closed
as moot. (2) REPO-FOR-SHARING: README rewritten as a mathematician's
front door; attic/ with reasons; .gitignore created; a genuine
mis-pointer in old README fixed. (3) INLINING DONE: article now
SELF-CONTAINED at 22 pp (Appendix B: decoupling lemma + C.1' port;
Appendix C: C_HLS = 16 full derivation); checker PASS. (4) MECHANICS
RESOLVED: wrong density weighting (79%) + MC sampler bias (21%);
corrected model hits all 34 configs; alpha=1 headline 0.8589 pred vs
0.8589(15) measured; VERDICT CHANGE: additivity un-refuted at
alpha=1 — the old rejection blamed a model overstating L-dependence
by 60%. (5) HUGHES-RUDNICK: 196 cases at machine precision —
mutual validation of their theorem and our pipeline; the identity
audited the data and recovered 64 unscanned gamma<0.02 zeros
(overlay file; no published number affected) + found the
near-vanishing L(1/2, chi_15 mod 101) = 1.4e-4. New boxes: script
docstring translation; near-vanishing curiosity.

**15/8 13:28:** Monday follow-up draft fully refreshed:
English text (no-record scoping, Remark 7.2(iii) execution, five
rounds, 70 Lean theorems, decoupling, "asks nothing of you" tone
kept) + both fresh PDFs attached programmatically. The manual-attach
step is gone. Saturday board is CLEAR: every Opus box ticked, checker
PASS, two Fable escalations remain for Monday 11:00+.

**15/8 18:45:** LANDSCAPE SCAN LANDED (anthropic-riemann-
landscape.md) — three consequential findings: (1) THE SOURCE PAPER
WAS SILENTLY REVISED 13/8: retitled, Theorems A–E merged to A+B,
REMARK 7.2 DELETED including our 7.2(iii) anchor — v1 (our copy,
md5-pinned) still served at its original URL; article's quote and
bibliography now PIN v1 explicitly; a v1/v2 import diff agent is
running (does any imported statement's MATH change?). (2) OUR CELL
IS PUBLICLY NAMED at idea level: zeta-23-lean issue #5 (12/8,
"Slashbin", Bitcoin dev, dormant, disclaims priority, has emailed
Chandee) states the exact H₂(λ) curve and 11/12; neighbouring cell
7.2(i) was CLOSED in 29h by another independent actor (paper+Lean).
Time window estimate: 3–8 weeks. (3) No correctness disputes
anywhere; coverage broad but shallow (no Tao/Quanta/Woit); blind
spots honestly listed (X, Zulip, mathstodon). OUTREACH CHANGE
queued for Fredrik: CLLR note moves UP and should OPEN by
acknowledging issue #5 — arriving second with the same curve plus
zero side + Gevrey + Lean reads as the serious version.

**15/8 18:57:** V1/V2 DIFF VERDICT: ALL CLEAR — zero
mathematical changes in anything we import (Lemma 5.4 hypotheses
word-for-word identical; v1 Theorem E survives as v2 Theorem B;
issue #7 was a PDF-extraction artifact — both v1 and our inlined
proof correct). Six of our imports have NO v2 label (Prop 4.4/4.5,
Lemma 3.3, Remarks 5.9/5.10, App A/C, the λ-parametrization) —
staying pinned on v1 is not just hygiene but necessity. BONUS
FINDS: v2's own Prop 5.5 has a regression (collapses v1's four
cross-term bounds into a uniform bound its unchanged proof does not
support); v2's new Lemma 5.6 window functional R(ψ) is an
OPPORTUNITY (box added: evaluate on our taper). Citation hygiene
applied (package numbering note now pins v1 explicitly); v2
archived in external-review/ (md5 ff399ee5…, title page dated
Aug 11, no changelog inside). Checker PASS.

**15/8 18:59:** CLLR OUTREACH DRAFTED (the landscape scan's
top recommendation): English email to Chandee, opening by openly
acknowledging issue #5 ("the question is his as much as anyone's;
I arrive second with it — what I can offer is the worked-out
version"), leading with H2(lambda) = their Lemma 9 function without
GRH + the strip-conditional theorem + 70 Lean lemmas; review
package attached; asks for nothing beyond interest. Address
verified via KSU. Decision entry in PLAN-HUMAN (send/edit/widen).

**15/8 19:20:** SCRIPT DOCSTRINGS TRANSLATED (28 files;
AST-identical to HEAD after string normalization — zero functional
changes proven mechanically; 183 display strings audited for
syntactic position). REAL BUG CAUGHT: zeta_synth.py execs a prefix
of zeta_gram.py split on a SWEDISH COMMENT as marker — naive
translation would have silently overwritten G_zero/tau/meta.npy;
both sides translated consistently, exec'd prefix AST-verified.
Nine frozen-log scripts keep Swedish emitted strings (tracked
evidence) with in-file explanations. Pre-existing find: fejer_check
.log stale vs HEAD script — box added. CLLR draft revised per
Fredrik: the acknowledgement now cites only the VERIFIABLE public
issue #5, not the unverifiable claim that Chandee was emailed.
Checker PASS.

**15/8 19:20:** CLLR draft rev 3 (Fredrik): the issue-#5
acknowledgement REMOVED entirely — "we stand for our own question
independently of others"; the letter opens directly with the work
and claims no priority in either direction. Cleaner: no reliance on
unverifiable third-party actions, no priority politics. PLAN/
PLAN-HUMAN synced.

**15/8 21:02:** CHANDEE EMAIL SENT by Fredrik (rev 3).
Two of three outreach letters are now out (Kurlberg 15/8 midday,
Chandee 15/8 evening); the Goldston/Suriajaya follow-up is loaded
for Monday. ALSO: Fredrik found an UNKNOWN ~85-pp Anthropic
COMPANION VOLUME ("How the two-thirds argument was found: two agent
runs and their literature" — Claude's own account from the run
logs, no human editing; md5 152d1454…, archived in
external-review/) which our landscape scan missed; an Opus reader
is on it with focused questions (v1→v2 revision motives §10, the
campaign's other outputs §12, family/Dirichlet mentions,
methodology parallels, literature appendix).

**15/8 21:08:** FULL zeta-23-lean TRACKER SWEEP (Fredrik's
prompt — the landscape scan had only covered #5/#7). Key: #9 is a
serious ADJACENT-COMPLEMENTARY Lean bridge (EulerStiffness interface;
Dirichlet twists inhabit it, kernel-checked) — possible dependency/
collaboration for OUR prime-side Lean work (box added); #8 shows
independent verification teams auditing the source; #5 still
unanswered by Anthropic; PR #11 (open) is comparator audit hygiene.
Nobody on the tracker attempts the analytic family extension.
Landscape file updated with the sweep.

**15/8 21:28:** SIMPLE/DISTINCT VERIFIED FROM PRIMARY
SOURCES — our 2/3-simple claim IS licensed: v1's Theorem B/E state
"simple and on the critical line" verbatim (N₀ˢ defined with m_ρ=1;
Prop 4.4(ii) builds P₁ from simple on-line zeros only), and OUR
chain constructs "simple" at our own inlined Step 2 — self-
contained; the only remaining source ingredients (blocks, Gabor-
Poisson) are chi-blind structural facts. The companion volume's
"distinct-only" account was an accurate record of a SUPERSEDED
intermediate run state (the weaker Prop-4.5/F(λ) branch, upgraded
by their referee Y within hours). No red row needed. ALSO APPLIED:
import-convention sentence (fixed λ<1); kernel-class caveat at the
67.25% site; Bombieri 2000 bibitem + attribution at lem:blocks;
Garunkstis-Paliulionyte 2025 row (fixed-modulus t-aspect group,
abstract-verbatim, honest unverified-details note); independent
human proof of rank-trace (informal note Lemma 3.4, unitary-orbit
route) cited as corroboration at both import sites; referee-X
credence 0.4 logged in proof-audit as external calibration ceiling
(their lemma-confidence 0.99 — the doubt is entirely the imported
prime-side background). Checker PASS. The rank-trace lemma now has
THREE independent proof routes on record: v1's von Neumann route,
the informal note's unitary-orbit route, and our inlined port.

**15/8 21:47:** EXTERNAL REVIEW v3 (of the 23-pp manuscript;
archived) — verdict "ytterligare ett steg åt grönt"; praises the
decoupling ("verklig förbättring av bevisarkitekturen, inte bara
bättre exposition"), the inlined rank-trace, the same-sign
correction; RETRACTS its own earlier Dickinson objection. Applied
all six recommended fixes (see PLAN); the key one: STATUS
HARMONIZED — the Lemma-5.4 majorant matching is now DECLARED in the
gaps section and the Theorem 1.1 status note as Part I's ONLY
remaining self-declared analytic gap (v3: "inte en meta-gap...
ett kvarvarande analytiskt bevissteg"). Also: v3 caught my
8pi/log q rate as eps0=1-specific (correct general rate
O((log q)^{-eps0})) — second time tonight an external eye caught a
rate overclaim. Package mirrors synced; checker PASS. v3's closing:
"därefter är det den externa expertattacken som avgör om satsen
håller" — which is exactly where we are: three letters out.

**15/8 21:56:** EXTERNAL REVIEW v5 (2 pp, archived) —
confirms every v3 fix landed ("faktiskt åtgärdade, inte bara
omformulerade"); status table now reads "highly developed proof
candidate with one explicitly isolated analytic matching step still
open". Applied its five text fixes (abstract softening, meta-gap
phrasing, section-6 both-weights opening, R5 same-sign derivation,
version 1.6-draft). DEFERRED the Theorem->Main-Claim relabel with
documented rationale (status note carries the honesty; B.6 closes
Monday; sent letters cite Theorem 1.1) + a CONDITIONAL box: if the
matching fails Monday, downgrade AND notify recipients. v5's
recommended next action = exactly our Monday plan: "Skriv Lemma-5.4-
matchningen rad för rad, eliminera ordet log-factors, verifiera
o(1) för varje epsilon_0 > 0". Checker PASS.

**15/8 22:11:** PACKAGE SYNC RELEASE (v2-sync, 11 pp) —
all 8 items from the package-v5 review: sec:R now presents the
DECOUPLED R2 route with the B.6 extract and the cycle as history;
the stale opposite-sign word fixed; both weight structures spelled
out in architecture/sec:R/R5-orientation; (5.10) row notes the
same-sign weight is derived, not imported; Q-references fixed;
factor-2 accounting made explicit (charged to Re S = (S+S̄)/2 +
splitting, not to the inequality); version line v2-sync/1.6-draft;
abstract requoted. Checker PASS, mirrors token-identical. THE
EVENING'S EXTERNAL REVIEWS (v3, v5, package-v5) found ZERO new
mathematical objections — only status/sync hygiene; the risk
picture is now "one specific, localized, testable blocker"
(the Lemma-5.4 matching, Monday's Fable job).

**15/8 23:14:** R(psi)-FUNCTIONAL EVALUATED (Sunday-package
science item): v2 Lemma 5.6 read exactly (psi = phi^2 rescaled —
portability warning recorded: square the right object!); self-tests
at machine precision; MAPPING CONFIRMED (our 1/lambda + lambda/3 IS
m_lambda at psi_0; cost additive, never a ratio). VERDICT: cross-
check PASSED, no discrepancy — lem:diag derives from OUR window
correctly, nothing assumes the flat window. POSITIVE FINDING: at
ramp width w = 1/L the taper costs O(1/L) = O(1/log q) — TWO log
levels below the theorem's error term: Gevrey tail control is
asymptotically FREE in the window constant. SHARPENING AVAILABLE
(deferred, box added): MT profile under the same ramp lifts
2/3 -> 0.6725007 (the source's zeta constant, now reachable in the
family). Also verified: v1/v2's window constants all arithmetically
correct.

**15/8 23:14:** EXPERIMENT 5.4 — SOLVER A SEALED. Return
message per protocol, zero content: "Sealed. RESULT.md written:
1150 lines. Process completed without crashes: yes." The
coordinator (this log's author) knows nothing else — not the
verdict, not a formula. Envelope untracked in experiment-5.4/opus/,
awaiting solver B (Fable, Monday 11:00+) and the blind A/B
comparison.

**15/8 23:17:** TAIL + TRACE PROOFS INLINED (article
24 → 27 pp; Corollary 3.5 got its first proof too) — EVERY
load-bearing lemma is now locally proved, zero [GAP] markers.
Honest statement correction: lem:tail's polynomial factor is
D₀ ≍ l², not √D₀ (two √D sources conflated in the old outline;
downstream unaffected, footnoted). Two flagged side-finds FIXED:
proof-audit B1 mis-attribution (divisor kernel/congruent_prime_
moduli_le belong to Part II, not Lemma 4.1) and the Appendix A.1
exponent (e^{-2/(3t)} → e^{-2/(9t)}, t = 2/(9k), matching draft +
Lean cauchy_envelope_bound; the final (k!)²9^k unaffected). Lean
footnote honesty: the sharpened inner constant is a composition of
two machine-checked steps, not one named theorem — now says so.
Checker PASS. NIGHT COMPLETE: all four Sunday-package agents
landed clean; solver A sealed; article fully self-contained.

**16/8 09:25:** BOUNDARY AUDIT APPLIED (article → 29 pp,
Version 1.7-draft). Three genuine finds fixed: I1 (uniformity
table's E1 row carried the retired Part-II attribution), I2 (SCOPE:
Lemma 4.4 advertised uniformity over T ≥ 1/X ≥ q — unreachable from
the polylog window AND uncovered by Lemma F, so the R2 weights are
uncertified there; the claim is now restricted to X < q/2 with the
reason written out, mirrored into the package), I3 (the same-sign
DIAGONAL m = n with m² ≡ ±1 was uncovered — real instances q=5,17,41;
now stated and absorbed; the old justification "m=n=1 excluded by
the off-diagonal restriction" was itself wrong and is replaced by
Λ(1)=0). Small hypotheses tightened (q ≥ 5 into §1, L ≥ 4, B.4 band
[7.06, 32.18]). ADMISSIBILITY BLOCK added after Theorem 1.1 with
explicit q0 (1e982/1e169/1e77 for eps0 = 0.5/1/2), Q > q0² for the
bridge, and the honest liminf sentence: H(λ(q)) ≥ 2/3 − 0.01 needs
q ≥ 10^(10^29) — "the constant 2/3 is the limit, not a value
attained at any modulus a reader is likely to have in mind; what q0
buys is that the statement is non-vacuous". The fix agent REFUSED
to copy the audit's H_eff trajectory (did not reproduce: +0.203 vs
+0.104) — discrepancy boxed for reconciliation. Three items
reported-not-applied (I8/I9b/I10) also boxed. Checker PASS.

**16/8 09:28:** EMPIRICAL CERTIFICATE CHECK — the lowest-
level test of Theorem 1.1, never run before. CERTIFICATE HOLDS:
80,153/80,153 per-character instances across 49 moduli, lambda in
[0.38,1.2], zero violations; normalizations self-tested to 1e-12
(Poisson identity to 1e-11). LEMMA 4.1 (trace) CONFIRMED ~1000x
beyond its proved bound (measured prime-sum error 3e-4 * avg N vs
proved 0.04-0.29). LEMMA 4.3 (diagonal/Frobenius) confirmed to
2-3% against the EXACT finite-L window prediction, which itself
tends to 1/lambda + lambda/3 to five digits. THE o(1) IS VISIBLE
and is O(1/L) = O(1/(lambda log q)) — fits -2.06/L and -1.48/L.
Best achievable value 0.4357 at q=1009 (65% of the asymptote);
seeing 2/3 would need q ~ 6e13 — consistent with this morning's
admissibility block. BONUS: THE FEJER 0.82 DEFICIT IS RETIRED as a
taper artifact of that statistic (the 8% raw excess is the ramp,
O(w/L)) — the puzzle that consumed days is explained from a
completely independent direction. CAVEAT TO ACT ON: the article's
"w = 1" normalization is LOAD-BEARING (the proportional taper
converges to 1.5038 != 1.4111) — box added.

**16/8 22:01:** LOOSE-ENDS BATCH + PART II NOTE.
(1) H_eff DISCREPANCY SETTLED BY FORENSICS: the boundary audit
evaluated q^{-1/2} as (log q)^{-1/2} — that single substitution
reproduces EVERY published H_eff number and nothing else does
(trajectory and all three roots matched to the digit). Corrected
throughout the audit; one tex number had inherited it (the eps0=0.5
threshold q0: 10^982 → 10^914, bridge Q: 10^1964 → 10^1828) —
eps0 = 1 and 2 unaffected since A7 binds there. Agent flagged
going beyond brief and showed the arithmetic; verified.
(2) The ramp width w is now DEFINED in §1 as an absolute constant
(it never was) with the load-bearing paragraph: under the
proportional taper the limit changes to 1.5038 vs m(0.9) = 1.4111,
and — the trap — the wrong convention looks BETTER at accessible q.
Downstream checked: every later use takes w = 1 explicitly.
(3) I8/I9b applied as conditions (C_rho^2 absorbed, lambda >= 8/9
noted with the observation that nothing downstream needs the
rounded exponent; D0 <= T displayed at its point of use in
lem:tail Step 4). I10 split off as still-open (needs the T-range
argument).
(4) FEJER INVESTIGATION FORMALLY CLOSED: dated section stating what
is superseded (the residual-to-arithmetic inference; 0.82 as a
family observable) vs what survives (per-q drift, GUE verdict —
now sharpened by an independent route, every pre-registration,
the 0.954 rejection).
(5) PART II NOTE BUILT (13 pp, decision aid): article would go
29 → 25 pp; C_HLS determined to be Part II-only (three use sites,
all Part II) and moved. Key assessment for Fredrik: the split makes
Part II MORE candid, since the current compression hides the module
ledger and the exponent discipline behind a "no open rows" claim.

**16/8 22:23:** FULL-READ REVIEW OF v1.7 (45 findings,
2 CRITICAL) APPLIED — and both criticals were OUR OWN PATCHES
COLLIDING. C1: the article gave two opposite verdicts on
circularity; the honest passage (Appendix B.5) won and the
optimistic sentence I added yesterday on the v5 reviewer's advice
was REMOVED. Part I now declares TWO open items: (G1) the Lemma-5.4
matching, (G2) whether the surviving Lemma 4.4 <-> (R5) pair is
well-founded. "The R2 branch is closed" replaces "the reduction is
acyclic" everywhere (abstract, status note, §6, §7, package).
C2: yesterday's X < q/2 scope restriction excluded exactly Theorem
S's regime — resolved as a MISATTRIBUTION (§6 was never Theorem S's
zero side; its prime side is the named hypothesis P(lambda)), so no
new assumption was needed, but the claim "the zero side is Section
6's machinery (complete)" was false and is gone. Nine majors fixed
incl. Lemma 3.2 restated for Ahat (it was false as printed for
Ghat). The fix agent CORRECTED THE REVIEW'S OWN NUMBER (criterion
12pi not 8pi; crossover 10^92991). Article 29 -> 32 pp, package
11 -> 12. Small follow-ups done: m8 residue count (up to four when
q = 1 mod 4), the note's I6 scope overclaim mirrored to the
article's correction. Checker PASS at the baseline warning set.
CONSEQUENCE FOR MONDAY: Fable has TWO questions now, not one.

**16/8 22:53:** EXTERNAL REVIEW v6 APPLIED — THREE
obligations, not two. The reviewer's argument for elevating the
diagonal import (G3) is accepted and is a good one: the step
produces m(lambda) = 1/lambda + lambda/3 and hence BOTH 2/3 and
5/6, and today's discovery that the taper convention alone moves
the limiting constant (1.4111 vs 1.5038) shows the unwritten
import specification hides exactly the kind of detail that matters.
Our own fix agent had written "the specification is still owed" —
v6 drew the correct conclusion from the same fact. ALSO: G2 renamed
from the diffuse "well-foundedness" to the concrete "(5.10)
weight-import audit" (write out the two inner integrals and the
outer constant b in OUR normalization — derived here, not
transcribed); the q0 section retitled "Conditional admissibility
audit" with the honest sentence that the thresholds are not
effective thresholds until G1-G3 are discharged. Abstract, status
note (both copies), §7, B.5 and five package sites swept.
Article 32 -> 34 pp, package 12 -> 13. Checker PASS at baseline.
v6's verdict: "Om G1-G3 går igenom rent förändras statusen på
riktigt: då ser jag ingen kvarvarande självdeklarerad load-bearing
lucka i Part I." Monday now has THREE briefs (order G1 -> G3 -> G2).
The Part II split is now the FOURTH reading to recommend it —
Fredrik's standing decision, with the note built as a decision aid.

**16/8 23:10:** EXTERNAL REVIEW v7 APPLIED (v1.8-draft,
35 pp) — with TWO DELIBERATE DEVIATIONS, the first time a review
recommendation was declined on editorial rather than owner-decision
grounds. ACCEPTED after independent verification: the diagonal
coefficient inconsistency (statement said phi(q)/(q-2) = 1 + O(1/q),
proof correctly uses the principal-subtracted [phi(q)-1]/(q-2) which
for prime q is EXACTLY 1 — verified in one line, real bug, swept
through statement/(R4)/Lemma 4.2/package); the dependency-text
leftovers; the bridge threshold precision (Q > q0 suffices for the
W-weighted version — a reviewer telling us we may claim MORE, which
is reassuring against hedging drift). DECLINED: renaming q0 to
q_audit (churn that must be undone; the semantic tension fixed by
wording instead, with a footnote recording the suggestion and the
reason). MODIFIED: the (q-2) weight is a REPRESENTATION question,
not an error — raw sums carry W, per-modulus averages carry
W(q-2) = the CIS convention; both now stated, raw sums used
consistently. Build id added to both title pages (self-referential
hash convention noted). Checker PASS.

**16/8 23:47:** REVERSE AUDIT APPLIED — the weekend's most
important correction. Fredrik asked whether we had changed things we
should not have; the audit found we had. Root cause, now a STANDING
RULE in PLAN: external reviews were treated as authorities on the
SOURCE PAPER rather than as readers of THIS article; nobody re-opened
the source PDF before applying their claims about it.
FIXED (each source claim re-verified by the applier, page by page):
(1) the live self-contradiction in Lemma 4.4 (statement vs proof) —
honest scope restored: the four counting estimates ARE uniform in
T >= 1 at fixed lambda < 1; X < q/2 is used in exactly ONE place
(the same-sign diagonal), and is scope, not validity, and NOT a
consequence of Lemma F. (2) The envelope error WE introduced from
v3: the split at |r| = 1 gave ∫psi >= 2L where the source needs
<< log L — fixed with the source's own construction, which is a
MINIMUM, not a split (2.17). (3) G3 REWRITTEN, not dropped: five
mis-citations fixed (§5.2 -> §5.4/Prop 5.6), §7.3 now cited (it
derives the transfer we called "asserted"), the taper argument
withdrawn (the source itself says "the reader loses nothing by
taking w = 1" and our window meets all five §7.1 hypotheses), the
suppressed 5-digit numerical confirmation restored; the honest
residual is q-uniformity of the §7.3 transfer at polylog T.
(4) G1 SHRUNK: the source PRINTS its log-factors, so the "hidden
(log q)^C" warning is withdrawn — substituting B^2 -> l^2 into the
source's stated conclusion is a full log q BETTER than we claimed.
Still open. (5) Four optimistic roundings corrected per our own
rule. (6) The (5.10) constant: ours is 2pi^2 times the source's —
now G2's first confirmed finding. (7) Abstract fixed (Gevrey-2 is
STRONGER than C^3, not weaker); case (i) had dropped an O(log X).
META: the applier applied the rule to the REVERSE AUDIT ITSELF and
caught its one unverifiable claim (T >= 1 uniformity for the o(Tl)
conclusion — the third term diverges at T = 1). Article 34 -> 36 pp,
v1.9-draft. Checker PASS. CONSEQUENCE: Monday's frozen G3 brief now
targets a question the source has already answered — must be
rewritten before use.

**17/8 11:40:** EXPERIMENT PROTOCOL EVENT, logged for
integrity: solver B and the G2/G3 agent were launched at ~11:05
WITHOUT an explicit model parameter (inheriting the session model).
Fredrik flagged that the session may have been set to Opus at launch
time — unverifiable from inside the session. Per protocol both were
STOPPED (solver B had only read the brief — no output written, no
seal compromised; the fable/ directory was cleaned of any partial
state) and relaunched with EXPLICIT model="fable". Lesson for the
experiment record: model-critical launches must always carry the
explicit parameter; inheritance is not auditable. The Opus full-read
of v1.9 (explicitly model="opus") was unaffected and continues.

**17/8 ~12:45:** EXPERIMENT 5.4 COMPLETE — SEAL LIFTED. Protocol
held end to end: frozen brief (14e8091), sealed solver A (Opus,
1150 lines, 15/8 evening), sealed solver B (Fable, 847 lines, 17/8,
relaunched once with explicit model= after an inheritance
uncertainty — logged), blind comparison (fresh Fable, files X/Y,
no model labels). OUTCOME: (1) BOTH solvers verdict CLOSES and
independently derive the IDENTICAL error bound (recomputation-
verified): |E1|+|E2| << c_rho L^3 l^2 Psi_0 (log T + log Psi_0 +
O(1)); (2) grades X=A- (complete, explicit constants incl.
c_rho <= 31.3), Y=B+ (sharpest diagnosis: the scale-mixing that
was C-1's root + B.6's false lattice-tail claim); disagreements
adjudicated from source: Y right on scales, X right on I'/E1;
(3) MODEL REVEAL: X=Opus, Y=Fable — comparable quality,
complementary strengths; (4) C-1 ADJUDICATED: NEITHER printed
accounting was right — each right about the half the other got
wrong; true matched-scale ratio (2+eps0)(loglog q)^2 (log q)^
{-(2+eps0)} = o(1) with two powers of log q to spare; even the v19
review's C-1 analysis was half-wrong (accepted G1's error bound);
(5) G1 VERDICT: CLOSES subject to three repairable conditions
(envelope = source (2.17) — already in place since the reverse
audit; E1 on I x I matched to the lattice span; main-term lower
bound stays (R1)/§5.4 content); full replacement text in
experiment-5.4/COMPARISON.md. WITH G2/G3 CLOSED THIS MORNING:
ZERO open analytic items pending the repair application.

**17/8 12:59:** VERSION 2.0-DRAFT — THE TITLE CHANGES. "Two thirds
of the low-lying zeros of Dirichlet L-functions, on average" — the
subtitle "a draft with declared gaps" is DROPPED: zero analytic
items are self-declared open. G1 closed with the full blind-protocol
provenance in Section 7; B.6 rewritten to the adjudicated one-scale
accounting (the phrase "log-factors" now occurs ZERO times in either
tex); both superseded ratios explicitly retired (C-1 resolved);
(R2) term added to the error budget and uniformity table. A.1
RESOLVED AGAINST LEAN: the machine proof certifies (9k)^k e^{-k}
(via pow_mul_exp_neg_le) — the review was right, the article's
(3k)^k was wrong AND internally inconsistent; corrected, and
c_rho = 2/3 = 2/sqrt(9) survives untouched with all of A.2-A.4.
The 8pi constant rederived as 16pi with all thresholds recomputed
(A7 still binds at eps0 = 1, 2 — q0 10^170/10^78 stand; A8 binds at
eps0 = 0.5: 10^3357). Lemma F's false "no lemma used" corrected
(Lemma 4.2's orthogonality named as the sole, cycle-free exception).
GP25 exclusion weakened to what the abstract supports. Status note:
the closures are INTERNAL to this project, not external validation
— unrefereed, Lean scope unchanged. Article 41 pp, package 15 pp
(v4-sync), checker PASS. The experiment protocol is now documented
in §8 methodology.

**17/8 ~13:30:** KURLBERG REPLIED (11:35, within 21h): suggests Lean
formalization (already our path — 70 theorems) and writing to Levent
Alpöge; flags arXiv:2608.13637 (Alpöge–Furman) as a possible scoop.
DEEP-READ VERDICT: NOT SCOOPED — their Dirichlet content is Theorem
B (fixed primitive chi, t-aspect, six-line proof, threshold
T0(psi,chi), no conductor uniformity — empty at polylog T); no
family averaging, no orthogonality, no Gevrey; the family remark did
not survive to print. Our cell remains unoccupied — and the AF paper
is a GIFT: stable arXiv citation for the surviving imports (v1 stays
pinned for four v1-only items incl. Remark 7.2(iii)), Lean covers
their Theorems A+B in zeta-23-lean, provenance printed honestly.
COMPETITION: route public in v1, toolchain proven — "weeks not
months if anyone points the pipeline at it"; no signal of intent;
moderate urgency to post. ACTIONS: article integration agent running
(AF row, AF26-primary citations, v2.1); TWO DRAFTS in Gmail for
Fredrik: reply to Kurlberg (the disjointness explained precisely,
thanks, updated package attached) and the Alpöge letter (the
extension sketched in v1's Remark 7.2(iii), the disjointness of the
regimes, review package attached).

**17/8 ~15:50:** ZENODO DEPOSIT PUBLISHED by Fredrik:
doi:10.5281/zenodo.21980225 — manuscript v2.1 + review package +
full repo snapshot (8d38bb2), CC BY 4.0, ORCID-linked, DOI reserved
before publish. The letters were sent after the deposit. Form filled via browser automation (two field mishaps —
description landing in the author modal's affiliation box and a
stray MeSH chip — both caught and cleaned before save; final state
verified field by field). DOI added to the article's thanks block
and README.

**17/8 ~16:45:** ALL THREE LETTERS SENT by Fredrik: (1) the Kurlberg
reply — threaded correctly after a broken-draft fix (HTML-escaped
Message-ID was the bug), neutral wording, disjointness explained,
DOI, the endorsement request; (2) the Alpöge letter, with the
Remark 7.2(iii) lineage and the public DOI;
(3) the Goldston/Suriajaya follow-up — with AF26, the DOI and the
honest status. FIVE mathematicians now hold the material. The
Zenodo deposit (doi:10.5281/zenodo.21980225) preceded every send.
Next per plan: MT-profile sharpening as interim work (2/3 -> 0.6725
= AF's own constants), then formalization IF expert feedback clears
the analytic chain; the cloud routine still checks inboxes tomorrow
09:00.

**17/8 ~18:40:** MT-PROFILE SHARPENING DONE — article v2.2-draft,
48 pp (from 43), checker PASS 0 failures. The PLAN's POST-B.6 option
executed as a **derivation**, not a citation, and written as a
SEPARATE Appendix D, "The Montgomery–Taylor variant" (Theorem
1.1-MT, unnumbered so no counter drift). The 2/3 form stays primary:
Theorem 1.1 and its proof are untouched, the new appendix is
self-contained, and three short cross-pointers (§1 after the
theorem, the `b` definition, the assembly's H(λ) line) are all the
main text gained.

The claim chain was verified rather than assumed, and it held:

1. **The five §7.1 hypotheses** for φ_MT = cos(√2λu/L)^{1/2}·ϱ_B,
   each checked with explicit constants. The pleasant find:
   ‖φ'‖₁ = ‖(φ²)'‖₁ = **2 exactly**, same as the flat top (evenness
   + unimodality + φ(0)=1), so (G3)'s |Φ(x)| ≤ 2/|x| is untouched.
   ‖φ''‖₁ ≤ 13.1, ‖(φ²)''‖₁ ≤ 32.6 — flat-top values + O(1/L).

2. **The Gevrey machinery does extend, and cheaply.** New Cauchy
   envelope: (cos z)^{1/2} is holomorphic on |z−x| ≤ 4/5 for
   |x| ≤ 1/√2 (nearest zero of cos at 0.86369), |F| ≤ cosh(4/5)^{1/2}
   = 1.1564752, giving ‖(c^{1/2})^{(j)}‖ ≤ M₀ j! A^j with
   A = 5√2λ/(4L) = O(1/L). **The structural point:** the profile is
   Gevrey-**1** with an O(1/L) scale; the ramp is Gevrey-**2** with
   base 9; an analytic factor of small scale cannot degrade the base.
   It enters only through A/9 ≤ 0.033. Leibniz over the product —
   including the term the flat top does NOT have, (c^{1/2})^{(n)}
   living on the whole flat region of measure L — gives
   ‖φ_MT^{(n)}‖₁ ≤ 2 κ_MT R_n with **κ_MT ≤ 1.05**
   (= 1.041536 ramp × (1 + 6.90e−3 flat), w = 1, L ≥ 6).
   Hence **c_ϱ = 2/3 UNCHANGED**, C_ϱ → 1.05 C_ϱ ≤ 2.7e4. A.1, A.2,
   A.4 and the Lean certification A.5 are untouched. The cost the
   PLAN box budgeted ("redo Appendix A") turned out to be a 5%
   multiplier on one constant.

3. **Downstream.** m(λ) = 1/λ + λ/3 → m*(λ) = (cot θ + θ)/√2,
   θ = λ/√2, derived from Euler–Lagrange (v'' + 2λ²v = 0), = v1
   (7.4). H*(1) = 3/2 − 2^{−1/2}cot 2^{−1/2} = 0.6725007037,
   distinct 0.8362503518, H*'(1) = ½cot²(1/√2) = 0.6847550854 (vs
   H'(1) = 2/3). **The λ(q) endgame device survives verbatim** —
   only the slope changes. Lemma F: profile-agnostic, verified (pure
   character-sum identity, no window at all); app:hls likewise;
   G2/G3 profile-free; **G1/B.6 uses "φ = 1 on the flat top"
   nowhere** — it sees the window only through the envelope, i.e.
   only through the C_ϱ we just moved. a → √2 sin(1/√2) = 0.918725
   and b → 0.849228 (neither is 1 any more); b still cancels in every
   ratio, and 1/a ≤ 1.31 makes lem:tail Step 1 *better*. A3 restated
   as L ≥ 6; A7's root rises 0.43/ε₀ decimal digits (10^169.45 →
   10^169.88, 10^77.14 → 10^77.35 — both still round up to the
   quoted 10^170/10^78); A8 is strictly *easier* above q = 10^9.65.

4. **Numerics:** `mt_window_constants.py` / `.log` — closed form vs
   quadrature to 6.7e−16, 400 random perturbations confirming the
   optimality of ψ*_λ, the O(1/L) convergence rate (0.704570/L at
   λ=1), the Cauchy envelope against mpmath to j=12, the Leibniz
   ratio to n=80, and an A7 model that reproduces the published
   roots to two decimals.

No template-gap remained: every constant the appendix states is
derived in it. The kinship with AF26 is now visible in the printed
numbers — 0.6725 and 0.8362 are exactly what their Theorem A's
second sentence prints for ζ.

## 2026-08-17 19:03 — Hostile review of AF26 complete; verification pass launched

The hostile review of Alpöge–Furman arXiv:2608.13637 (af-review.md,
commit 6bbb6f7) came back with 4 ERRATA-GRADE, 3 MINOR, 4 NIT
findings and 17 items recomputed clean. All findings are prose-only;
the kernel-checked Theorems A and B are untouched, and in both
substantive cases (Prop 5.2's error exponent, Prop 5.5's cross-term
bound) the authors' own Lean already proves the correct form — the
natural erratum pitch is "make the PDF match your own formalization".

Before anything is drafted for the authors, the four errata-grade
findings go through the same discipline we apply to ourselves: an
adversarial verification pass (Fable, explicit model) instructed to
REFUTE each finding against the published PDF, the zeta-23-lean
declarations (`lem_ends`, `prop_cross_PPi`) read verbatim at tag
v1.0, and the PRZZ source text for the abstract-attribution claim.
Output: af-review-verification.md with per-finding verdicts
(CONFIRMED / WEAKENED / REFUTED) and a SAFE-TO-SEND line.

## 2026-08-17 19:12 — Erratum note drafted (not sent)

All four errata-grade findings survived adversarial verification
(af-review-verification.md, commit cb6b433): every refutation attempt
failed, verdicts CONFIRMED across the board, SAFE TO SEND. The two
wording cautions from the verifier are incorporated: E1 is framed as
"not delivered by its proof" (the Lean LX bound does not disprove
L²√X, it merely fails to certify it), and E4 cites GammaSideChi.lean.

An erratum note to Alpöge (letters/erratum-note-alpoge-furman.md) now
sits as a Gmail draft (pruzelius.se, id r1642137656669541258) —
addressed to Alpöge with a request to forward to Furman. Content: all
four items with page and Lean file:line citations, and the 17
recomputations that agreed.
Fredrik decides if and when it goes out — the first-contact letter
went to the same address earlier today.

## 2026-08-17 19:36 — External comparison document assessed: obsolete on arrival

A new external document (jamforelse_alpoge_furman_pruzelius_v1_7.pdf,
archived in external-review/, md5 35aaf1a0…) compares AF26 with our
manuscript — but with Version 1.7-draft (Aug 16) as its target, by its
own admission never having received anything newer. All six of its
action items were verified against the current v2.2 tex and found
already executed (G1–G3 closures, AF26 rebase, diagonal-coefficient
fix, retired cycle language, dropped subtitle). Its checkable claims
about the published AF (b := (1/L)∫φ⁴, w := 1, ∫Φ² = 2πbL, both
oscillation weights) were verified verbatim against the PDF and are
correct. Its one dangerous element: it anoints the published AF a
"canonical source" with no caveat, while our confirmed E2 shows
Prop 5.2's printed statement is not what its proof or Lean delivers —
statement-level porting would import an unproved bound. No manuscript
changes result. Full assessment: jamforelse-critique.md. The
convergence of its independently derived strategy with
scoop-assessment.md is a useful external validation data point.

## 2026-08-17 19:48 — v2.2 comparison document: accurate; one abstract improvement adopted

The corrected external comparison (comparison_alpoge_furman_vs_
pruzelius_v2_2.pdf, archived in external-review/) reads the right
manuscript (v2.2, git f239f23) and survived verification on every
checkable claim — MT constants (which exposed a last-digit error in
our own session notes, not in the manuscript), G1–G3 closure rows,
endgame description, AF dates. Its §7 repositioning advice was applied
in half: the abstract nowhere named the published AF paper, anchoring
only on the v1-only Remark 7.2(iii), so one sentence was added
(commit 797416d) naming arXiv:2608.13637 as primary reference with an
explicit neither-implies-the-other clause; the literal "extension of
Theorem B" framing was rejected as implying logical dependence. A
false alarm during verification — the abstract's "lie on the critical
line" title quote — resolved correctly: that IS the v1 title;
"are simple and" was added at publication. PDF rebuilt (tectonic),
checker PASS. Full assessment: comparison-v22-critique.md.

## 2026-08-17 20:20 — Outreach letter to Anders Södergren drafted (not sent)

Fredrik was tipped to contact Anders Södergren (Chalmers) — a strong
fit: low-lying zeros in families of L-functions is his research area
(Fiorilli–Parks–Södergren on one-level density for quadratic Dirichlet
L-functions; cusp-form and Maass-form family density papers), which
covers exactly the family-average and orthogonality layers our other
three recipients do not primarily represent. Letter drafted in Swedish
(letters/sodergren-letter.md), Gmail draft r-5608156484868292159 on
pruzelius.se with BOTH the manuscript (v2.2, build 797416d, includes
today's abstract change) and the review package attached — per
Fredrik's request the full paper goes along this time. Facts in the
letter verified: his position and email from his Chalmers homepage,
neighbor-cell percentages from our own abstract, DOI, blind-protocol
description, Lean counts. Fredrik clicks send.

## 2026-08-17 22:24 — R1 inlining executed: the −(q−2)⁻¹ accounting is now Appendix B.7

The declared writing task at (R1) is discharged. A Fable derivation
agent wrote the full accounting of the −(q−2)^{-1}-weighted bilinear
sums into the article as Appendix B.7 (~2 pp): the exact orthogonality
coefficients, the ledger showing the diagonal's −1/(q−2) half is
consumed inside Lemma 4.3's exact coefficient 1 (no double counting —
a subtlety the two-line summary had hidden), both oscillation weights,
and the two bounds with explicit constants: O₁ ≤ 6.3·L²X/(q−2) via
Montgomery–Vaughan (four bilinear Hilbert sums, 3π/2, |α±| ≤ πbL,
Σa²/δ ≤ 2.08XL) and O₂ ≤ 2·XL/(q−2) (2/log 4 weight, Plancherel,
Rosser–Schoenfeld Chebyshev). Verdict: the claimed bounds hold as
printed — no extra log factor. Main-term comparison on one scale:
ratios ≤ X/((q−2)Tℓ) ≤ q^{λ−1}, super-polylog at the endgame.
Citations at proof level with the numbering trap handled: v1
Prop 5.6 = AF26 Prop 5.4 (proof survives verbatim, checked against
both pinned PDFs; not among af-review's errata), v1 Lemma 5.2 = AF26
Lemma 2.2; the cross-term remark imports v1 Prop 5.7's four-bound
form and explicitly does not consume the published Prop 5.5
statement, per jamforelse-critique policy. (R1), the §8 inlining
note, B.5's scope note and the package's mirrored passage + import
list updated in sync; mirrored environments untouched. The MV
arithmetic and orthogonality coefficients were re-verified by hand in
the main session before commit. Both PDFs build (tectonic); checker
PASS with the identical pre-edit warning set. Carried flag: B.7 uses
Rosser–Schoenfeld 1.03883 in two places and inherits B.3's existing
note that RS constants get quoted from a fixed reference before
publication.

## 2026-08-17 23:06 — I10 resolved: Theorem 1.1 is T-range robust, in the CIS shape

The last pre-G-cycle escalation (proof-audit §C4(i)) is closed with
the strongest available verdict: Theorem 1.1 holds, same
O(1/loglog q) rate, uniformly for every T = T(q) with
(log q)^{2+ε} ≤ T ≤ (log q)^A — the same hypothesis shape as CIS's
range condition, reaching down to exponent 2+ε where CIS needs 6 and
Sono needs 2. A Fable audit swept all 19 T-entry points in the chain;
every one is range-tolerant, none consumes the exact value. The three
gates: the density scale l = log(qT/2π) (perturbed only by
O_A(loglog q)); the divisions by the budget Tl (decreasing in T,
endpoint-controlled — where ≍-constants are absorbed; Lemma 4.4 was
already printed with the range hypothesis); and the upper-side
constraints (A5 tolerates log T = o(log q/(loglog q)²), trace Step 4
needs only T = q^{o(1)}). Applied to the tex as a run-in robustness
paragraph before Corollary 1.1; the prior-work table's ≍ overclaim
(finding I10) is upgraded to the honest range form; the bridge
remark's alignment disclaimer is replaced by a derived common-window
variant of the corollary (weighted: immediate on supp W; unweighted:
above the √Q split with A+1 at the bottom of the range — the small-q
arithmetic (2 log q)^A ≤ (log q)^{A+1} re-verified by hand in the
main session). The family-axis non-comparability with CIS/Sono and
the no-record stance are retained verbatim. Package synced: bridge
scope note + Question 5 addendum redirecting reviewers to attack the
common-window derivation. proof-audit §C4 now 🟢 with both
escalations resolved; boundary-audit I10 row and PLAN box closed.
Both PDFs build; checker PASS, mirrored environments token-identical.
Deliberately untouched: the abstract's and Corollary 3.5's fixed
T-choice statements (true at the fixed value); the q₀ table is not
recomputed — the tex records how thresholds scale under T-constants.

## 2026-08-17 23:40 — v19 minor/NIT sweep applied; m-4 fixed in the main session

The v19 read's MINOR and NIT findings are processed against the
current v2.2 text (an Opus sweep with per-finding re-verification —
five of twelve minors turned out ALREADY-FIXED by the intervening
G-cycle, exactly why re-verification was mandatory). Applied, with
arithmetic re-derived where claimed: m-5 (A8 now charges the trace
terms 4× like the buffer; exact roots move in the third decimal,
10^3356.95/10^47.42/10^6.77 — no quoted threshold moves), m-7
(narrowed: divisor-loss collision in Lemma 4.4(iv)(b) → X^{o(1)}
notation), m-8 (LOAD-BEARING: Lemma F(iv) proves B̄_I² ≤ 0.229·l²
but the whole downstream accounting chain quoted 0.229·ℓ² — a false
strengthening since ℓ < l; the chain is converted to l, verified in
the main session against Lemma F's own statement), m-9 (the three
smoothness statements now cohere: source ramp C³, shared hypothesis
list C²_c, ours C^∞), m-10 (case (iv)(a) diagonal: the printed
O(log q) both dropped the ≍L weight and underclaimed the √q saving;
now (log q)²q^{-1/2}, mirrored statement synced in both files), m-11
(all 12 uncited bibliography entries now cited at their natural
sites; nothing pruned; [paper] untouched), m-12 (Vinogradov exponent
inversion: the k ≤ X^{2/5} route is blocked on λ ∈ [5/3, 2), not
"λ ≥ 5/2" — re-derived: λ−1+δ ≤ 2λ/5 ⟺ λ ≤ (5/3)(1−δ)), plus
NIT-2/3/5/6/7 and the v17 m5 (A5's where-used row: X ≥ 2 half added,
Lemma 4.4(iv)(a) named largest consumer) and v17 m8 package sync.
m-4 — hidden behind a v17/v19 numbering clash — was then fixed
directly in the main session: §1's "D₀/T < 0.14 always" contradicted
its own ε₀ = 0 limit 9/64 = 0.140625 ninety lines below; now stated
honestly with the old rounding recorded. Carried forward:
boundary-conditions-audit.md §1 still reflects the retired 8π and
now also predates the A8 factor-4 — flagged for a refresh pass.
Checker PASS (39 warnings; the 39th is a new benign basename
pointer in PLAN).

## 2026-08-17 23:44 — Front matter split: 219-word abstract + extended summary

Fredrik flagged that the abstract filled a full A4 page as one dense
block (762 words — 3–5× the length of a normal mathematics
abstract). Split executed: the abstract now carries the theorem, the
Remark-7.2(iii)/AF26 positioning with the disjointness clause, the
method line (inertia + family averaging + character orthogonality,
Gevrey-2 window), the closure status and the not-refereed line — 219
words. Everything else (sources-and-status detail, the window
paragraph, the two-axis positioning with the empty-cell claim, the
constants caveat, the bridge corollary, the Part II program) moved
verbatim-but-for-connective-tissue into an unnumbered "Extended
summary" between \maketitle and §1, with paragraph breaks and
run-in headers. A closing history note records the split. The
package's verbatim quotation of the v2.1 abstract got its locator
updated (the quoted closure sentences now live in the summary's
"Sources and status"; the orthogonality sentence remains in the
abstract). Both PDFs rebuilt; checker PASS.

## 2026-08-18 00:04 — Title change: the predicate, the regime, the family marker

Following Fredrik's title question, an external title review, and an
adversarial pass in the main session, the title is now "Two thirds of
the zeros of Dirichlet L-functions at polylogarithmic height are
simple and on the critical line, on average" (was: "Two thirds of the
low-lying zeros of Dirichlet L-functions, on average"). Three
motivations, each independently verified: (1) the old title never
stated the predicate — a fraction of zeros, but never that they are
simple and on the line; (2) "low-lying" collided with the standard
Katz–Sarnak/one-level-density sense (microscopic scale ~1/log q at
the central point) — which OUR OWN prior-work table uses in the
Hughes–Rudnick row, i.e. one term with two meanings in one document;
(3) the genre convention (Levinson "more than one third", Conrey
"more than two fifths", PRZZ, AF26) states the liminf with "more
than" exactly when the limit is exceeded strictly — our liminf is
≥ 2/3 exactly, so "Two thirds" without "more than" is the calibrated
form. The external review's own recommended title was REJECTED for
dropping "on average" — the family marker is the honesty qualifier
separating our cell from AF's Theorem B. In-text "low-lying" usages
renamed to the polylog-height phrasing (4 sites); the HR table row
and two verbatim bibliography titles keep the term in its standard
sense; a Terminology paragraph after the prior-work table records
the distinction and the rename. Package title synced. Both PDFs
build (title and running head clean; overfulls pre-existing),
checker PASS. Zenodo metadata update queued in PLAN-HUMAN.

## 2026-08-18 00:08 — Version 2.3-draft cut; Zenodo v2 upload staged

Version bumped to 2.3-draft (build id 8cd992b; the scope-note fix
rode along in the id commit 4da2239): the bump collects tonight's
B.7, the T-range closure with the common-window bridge variant, the
v19 minors, the front-matter split and the retitle under one version
number, so the Zenodo record's versions carry distinct titles cleanly.
Package bumped to v6-sync with the scope note rewritten to cover
2.2→2.3 (one checker lesson: quoting the new title verbatim in the
scope note tripped the 1c-locality rule, since the title's key
phrase now also appears in §9 after the low-lying rename — resolved
by describing the title instead of quoting it). Checker PASS. Zenodo
staging directory prepared (scratchpad/zenodo-v2): family-theorem-
v2.3.pdf, review-package-v6sync.pdf, snapshot tarball of 4da2239,
and UPLOAD-NOTES.md with the paste-ready metadata (new title,
version, publication date, updated description). Upload happens in
Chrome with Fredrik at the Publish button.

## 2026-08-18 00:23 — Zenodo Version 2 published: doi:10.5281/zenodo.21986495

The v2.3-draft deposit is live (published 18 August 2026, version DOI
10.5281/zenodo.21986495 under the concept DOI 10.5281/zenodo.21980225,
which now resolves to it; v2.1 archived as version 1). Files:
family-theorem-v2.3.pdf, review-package-v6sync.pdf, repository
snapshot of 4da2239 — all three verified against local md5 before
publication (37a4ff07…/08a07f37…/be99c8b5…). New title on the record;
description lists what changed since the first deposit. Flow as
before: Claude filled the form in Chrome (one two-tab scare: Fredrik
was viewing the pre-save state in his own tab while the edits lived
unsaved in the automation tab — resolved by Save draft + reload);
Fredrik uploaded the 14 MB tarball manually (10 MB automation limit)
and clicked Publish.

Process note, credited to Fredrik: tonight's presentation-level
defects (scope note typeset before the title block, a clipped
overfull line, the one-page abstract, the title's missing predicate)
were all caught by HIM eyeballing the PDFs — our internal review
machinery reads content, and no pass had ever looked at the rendered
pages the way a first-time reader does. A dedicated presentation
pass is the obvious institutional fix.

## 2026-08-18 00:51 — Presentation pass round 1: 70/70 pages; blockers fixed

The institutionalized reader's-eye pass (all pages of both PDFs
rendered and inspected, bbox-scanned, warning-log cross-referenced)
returned 6 blocking, 18 noticeable and 5 cosmetic findings —
presentation-pass-findings.md is the record. The blockers are fixed
tonight, the worst being B1, which was really a content bug wearing
a layout costume: the prior-work table's two \footnote's (the AF26
Theorem-B-does-not-reach-our-cell argument, and the Dickinson
simple-zeros label justification) were silently dropped by LaTeX —
markers typeset, texts nowhere in the PDF, the markers fusing with
adjacent year/citation as apparent typos ON THE NOVELTY PAGE. Fixed
via footnotemark/footnotetext with the counter dance (22 other
auto-numbered footnotes made hardcoded marks a collision). Also
fixed: the three unbreakable-path margin blowouts (in-token
\allowbreak; the consistency checker's pointer parser now strips
\allowbreak — layout, not content), the 1–2 inch glue holes
(\raggedbottom both documents), the χ₀-bmod glyph collisions in
three table rows, the overfull (C.2) display (multline*), and the
strandable B.2 header. Verified: both footnote texts now appear in
the extracted PDF text; overfull count 27 → 24 (survivors are the
N1/N2 display queue); checker PASS. The open N/C queue is boxed in
PLAN under "Presentation pass (18/8)". Agent verdict pre-fix: 60/70
pages already read as a serious preprint; the four offender pages
were exactly the ones fixed here.

## 2026-08-18 10:18 — Zenodo v2.3.1 published; referee-terminology fix rides with 2.4

Fredrik published the restoration release while the terminology edits
were still being made — no harm: the published record
(doi:10.5281/zenodo.21990763) is verified complete and internally
consistent, exactly the staged build 73885e5 with snapshot fd639d5,
all three files md5-matched. The record's own description uses the
accurate wording ("internally reviewed through adversarial rounds").
What missed the train, by minutes: the in-PDF referee-terminology
accuracy pass (commit 01b791e) — prompted by Fredrik's observation
that our internal/external AI review rounds must not be called
"referee rounds", and that round counts ("five hostile referee
rounds", strip-theorem.md v0.5, an in-text credence figure) are
process history that does not belong in the article body. Those
edits are committed and will ship with v2.4 (together with the
presentation N-queue and the full process-narration cleanup boxed in
PLAN). To keep version labels unambiguous — the published 2.3.1 and
the working copy now differ — the working copy is bumped to
"Version 2.4-dev" / package "v6.2-dev". Convention noted for
two-driver uploads: Claude announces "staging frozen" before Fredrik
clicks Publish.

## 2026-08-18 11:02 — v2.4 step 1: process-narration cleanup applied

The systematic sweep (Opus agent + main-session review): 15 edits — 6
removals (fix-after-review archaeology, round counts, the package's
own version-history notes), 5 compressions (multi-layer "the version
before this one…" chains reduced to the single correction that
guards readers of circulated PDFs), 4 normalizations ("referee" for
our own rounds eliminated; the source campaign's account now
consistently says "AI referee", incl. a bracketed clarifier inside a
verbatim proof-audit quote). ~50 explicit KEEPs: the honesty
architecture (abstract closure sentence, §7 dated records,
methodology incl. the credence-0.4 ceiling and the like-for-like
round-count comparison with the source campaign — kept for symmetry:
their counts stand in the adjacent sentences), and ~35 single-layer
"an earlier version printed X" error-corrections that help holders
of v2.1–v2.3 diff their copies. part2-note.tex treated with the same
pass in the main session (6 sites: round-4/round-5 labels and
referee-checked wording → adversarial-review/independently-re-derived
vocabulary). All three documents rebuilt; checker PASS with the
byte-identical warning baseline.

## 2026-08-18 11:29 — v2.4 step 2: presentation N-queue applied — zero overfull hboxes

The layout batch (Opus agent + main-session mathematical review):
overfull hbox count 12 → 0 in the article, 1 → 0 in the package.
Applied: four displays to multline* with operator spacing restored
+ one inline promotion (N1/N2, with \emergencystretch=3em for the
unbreakable-inline-math residue); six non-floating bold table
captions, Tables 1–5 + package Table 1, ten in-text references
converted, a \keepnext guard for the one table still split from its
lead-in (N3/N4); a second \allowbreak in boundary-conditions-audit.md
tokens (N5); Lemma 4.4 restructured — the Scope note and the
16π-rate derivation now follow the lemma as upright body text
(N6/N10 checked in the main session: the lemma still asserts pair
weights + the three-term display + o(Tl), and both 16π consumers
cite the lemma only for its display, deriving 2π·8 = 16π at the
consumer site — nothing dangles; mirrors token-identical, checker
1e green); \textup{\texttt{...}} at four italic-body sites (N7);
Appendix D.5's three displays merged to gather* (N8); the p.8
text-style display promoted (N9 — the pp. 38/40 gaps turned out to
be flushbottom artifacts already cured by \raggedbottom); bold block
demoted to \emph (N10); bibliography essays relocated to a new
"Notes on the two primary sources" subsection with standard-length
bibitems left behind (N12); the package bracket reflowed (N13); the
package scope note moved off the title page to a closing "Version
history and scope" section with two directional pointers honestly
updated (N14); \tableofcontents added, pp. 2–3 (N15); "Reference"
retitled (N16); package geometry unified to 1.2in, package now 18 pp
(C1). Residue: three overfull vboxes of ≤ 3.4 pt (quarter-line page
overshoots under raggedbottom) — round 2 of the presentation pass
will judge whether they are visible. Checker PASS, identical
baseline; statement numbering and all 4 mirrors verified unchanged.

## 2026-08-18 11:42 — v2.4 step 3: presentation round 2 verified; release blockers fixed

Round 2 of the reader's-eye pass (all 73 pages) confirmed every
round-1 fix in print — footnotes typeset, zero margin overruns
anywhere (bbox-verified), TOC page numbers all correct, tables
numbered in order, geometry identical across the pair — and found
essentially no regressions from the layout batch. Its two release
blockers and the cheap noticeables are now fixed in the main
session: the near-blank final page absorbed via \enlargethispage
(the article is 54 pages again, References + address share the last
page); the title-page Zenodo line made future-proof (concept DOI,
"resolves to the latest deposited version" — it had advertised the
17 August v2.1 deposit); footnote markers attached to author names
(no more "2026²"); "Notes on the two primary sources" promoted to a
block \section* with a TOC entry, and the two bibliography pointers
to it now honest; the package's References promoted to a block
heading and given the published AF26 entry ahead of the v1
manuscript; "Version history and scope" likewise a block heading
(amsart renders \subsection* as run-in — the round-2 complaints 7–8
were a heading-level artifact); the corrected-declaration aside
moved out of the mirrored Lemma 4.4 statement into the Scope
paragraph in both files (mirrors re-verified token-identical).
Remaining from round 2: table rivers in the two worst narrow-column
tables and the small cosmetics (TOC ragged numbers, hard-coded table
labels, date-block layout) — queued in
presentation-pass-findings.md; none blocks the release. Checker
PASS. The pair now awaits only the version-stamp bump to become the
v2.4 release build.

## 2026-08-18 14:47 — Morning watch upgraded: all five expert threads, daily

The cloud routine (formerly a one-shot Goldston/Suriajaya reminder,
fired this morning) is now a daily 09:00 watch over all five
outreach threads — Kurlberg, Chandee, Goldston/Suriajaya, Alpöge,
Södergren — with the reply protocol embedded (error reports:
verify+fix BEFORE replying; endorsement offers flagged), one-line
reports on silence, read-only (drafting and sending stay in local
sessions with Fredrik). Model raised Sonnet → Opus per the standing
model policy. Next run 19 August 09:00.

## 2026-08-18 16:40 — part2-note circulation-safety: I6 already fixed, closure status updated

The PLAN box for part2-note's (I6) turned out stale in the good
direction: the item already carries the scope-violation correction
matching the article's §10 (fixed in an earlier batch, box never
ticked). The real staleness ran the other way — the note still told
its reader that Part I carries a self-declared open analytic step
(the Lemma-5.4 matching), which closed on 17 August. The honesty
paragraph now states the post-closure status: items closed with
dated records in §7, closures internal, nothing in either document
externally refereed, and the λ → 1⁺ inheritance restated
accordingly. The note is circulation-safe for the CLLR decision
whenever Fredrik takes it. Checker PASS.

## 2026-08-18 16:54 — boundary-conditions-audit.md refreshed against the current article

The audit file — publicly deposited in the Zenodo snapshots and cited
by the article as the source of its thresholds — no longer
contradicts the article. An Opus refresh pass (report of record in
the file's dated addendum, computations in
boundary_audit_refresh.py/.log) first REPRODUCED every 16/8 number as
a control (A8-with-8π roots and the H_eff forensics, digit for
digit), then moved what the 17/8 corrections moved: the 16π
derivation (C10, A8 roots, q₀ 10^914 → 10^3357 at ε₀ = 0.5, the
±-trajectory, the 24π crossover criterion), the m-5 factor-4 trace
charge (exact roots to 10^3356.95/10^47.42/10^6.77 — the
intermediate 16π-only state matches the article's claimed +0.05
movement exactly), the m-10 damage size, the m-4 buffer statement,
the weighted/unweighted bridge split, and a factor-10 table typo
found on the way (3e-4 → 3.06e-3). §6.1's H_dist error model had to
be reverse-engineered (buffer + off-diagonal, no trace — the only
model reproducing the old numbers); now documented. Everything else
verified as surviving by re-run, not assumption; all ten I-register
rows now closed (I1's self-referential claim corrected). PLAN's
historical 10^3356.90 exact root annotated as the M-2-state value so
the repo no longer shows two unlabeled "exact roots" for one
quantity. Checker PASS.

## 2026-08-19 00:43 — Night shift 1/3: formalization campaign plan delivered

formalization-plan.md (902 lines): a 42-node dependency DAG of the
analytic chain §3–§6 with per-node Lean status — 6 done in ZetaGap,
18 importable from zeta-23-lean, 3 Mathlib-direct, 15 genuinely new.
The reshaping discovery: upstream v1.0 carries far more of our chain
than the article's import inventory suggests — rank–trace and von
Neumann trace inequalities, the Gabor/Poisson grid identity, the
χ-explicit formula in L-function-free form, μ_κ/ℓ₁,χ with uniform
Γ-facts, MV-Hilbert, our exact ramp as rhoTwo, and above all
localCountChi_uniform_proof (conductor-uniform short-interval
density, one absolute constant over all q) — which retires the
plan's largest open risk. What upstream has nowhere: any sum over a
character group — confirming from the other side that the prime side
is ours. Three hardest nodes, all XL: Z12 (stretched-exponential
transform decay — upstream stops at the polynomial envelope), Z16
(trace-norm tail), A5 (the λ(q)-uniformity spine; upstream's own
docstring concedes q-dependence). Effort: 189–293 agent-sessions,
central ≈240, 11 milestones; the flagged realistic first target is a
hypothesis-bundled Theorem 1.1 at ~55% of that (the family analogue
of upstream's thmE_A). Import verdict: vendor into ZetaGap/Upstream/
(same Mathlib pin today, frozen SHA, Apache-2.0 attribution cheap) —
but take rhoTwo and the strip machinery while leaving upstream's psi
envelope behind: inheriting their polynomial decay is the likeliest
way to formalize a false theorem given the ramp-width warning.
Week-one list of five lemmas with signatures, two candidates removed
after turning out already proved upstream. Campaign remains gated on
expert feedback per PLAN-HUMAN; the plan is now on the shelf, ready.

## 2026-08-19 00:44 — Night shift 2/3: the window hunt ends in an optimality proof

window-hunt.md + window_hunt.py/.log: the exploration collapsed into
a proof candidate. The window functional m_λ(ψ) is EXACTLY diagonal
in the cosine basis cos(nπ(u+½)) with all quadratic coefficients
positive — strictly convex, separable — so ψ* = cos(√2 λs) is the
unique global minimizer over all of L² (no positivity, evenness or
admissibility constraint used; all constraints inactive at the
optimum). MT's 0.6725007036794…/0.8362503518397… is a hard ceiling,
flat 2/3 sits at a permanent gap 0.005834. Controls: flat and MT
constants reproduced to 16 digits by two independent evaluators
against the repo's own scripts; corroboration by cos^θ scan, 192
Nelder–Mead runs (all driven back to MT, best excess +0e+00), exact
Hessian match, ansatz-free Nyström + FEM solves converging to the
same profile, and a 4000-profile coercivity sandwich. Extra finds:
(1) the [CCLM17] citation in Appendix D is removable — a
self-contained convexity paragraph would replace it AND remove the
inherited kernel-class caveat from the profile question (D.5 today
proves only stationarity); (2) an independent two-line derivation of
the MT constant from the cotangent partial-fraction expansion;
(3) finite-L plateau optimization gains only ~0.08/L² and the O(1/L)
rate constant 0.704570 is not profile-improvable. All of it is
agent-produced mathematics: boxed in PLAN as a Fable-tier hostile
verification BEFORE any of it touches the article. No candidate
beats MT, so no discovery-verification is needed — what needs
verification is the proof we want to cite.

## 2026-08-19 01:15 — Night shift 3/3: the L(1/2) near-vanishing mystery, solved

l-value-mystery.md (+ lvalue_mystery.py/.log, the 747 s qmax=2000
run): |L(½, χ₁₅ mod 101)| = 1.40075×10⁻⁴ — reproduced to 60 digits
by two independent evaluators (Hurwitz vs completed/incomplete-gamma,
both validated against L(½,χ₋₄); two evaluator bugs caught by the
validation gate before any conclusion: the n^κ factor invisible for
even χ, and ε(χ) vs ε(χ̄) in the split identity). Cause: the trivial
and beautiful one — a single simple zero at γ₁ = −5.54×10⁻⁵, with
the next zero 28 717× farther out; not a pinch, not a small-order
effect. Smallness verdict: a 1-in-320 fluctuation within its own
family (CUE small-value law) — but across the full sweep of all 301
prime families q ≤ 1999 the probability of seeing one this extreme
somewhere is 0.61: q = 101 is TYPICAL, ranking 2 of 301. The record
holder is q = 971, χ₃₆₆ with |L| = 1.32×10⁻⁶ (γ₁ = −6.5×10⁻⁷), and
all six record holders share the one-low-zero structure —
Hughes–Rudnick §8 arriving on schedule. One honest wrinkle recorded:
rescaled family minima follow the predicted power law but run ~40%
above Exp(1) (KS rejects; calibration offset from leading-order N,
interpolated ρ_N and in-family dependence — not a failure of the
linear law). Curiosity box: closed. Process note: the night-shift
2/3 commit's git add -A swept intermediate lvalue files while the
detective was still writing — final versions committed here; lesson
logged (scope git adds while agents run).

## 2026-08-19 10:07 — Night shift 4/4: MT optimality proof VERIFIED; Appendix D upgraded

The Fable verifier's report (window-hunt-verification.md) confirms
the exploration agent's proof in full: the diagonalization is exact
(all parity blocks, verified symbolically), the linear-term
structure exact, the convexity constant 1 − 2/π² right, the
minimiser cos(√2 λs) unique over L² on the slice for every
λ < π/√2, the cotangent identity a theorem, and the constants
0.672500703679…/0.836250351839… hard ceilings for this
certificate's profile freedom. Verdict: APPENDIX-D UPGRADE
safe-with-changes — applied with the verifier's exact repairs: the
Remark now carries the self-contained coercive-strictly-convex
argument with the eigenvalue bound, and \cite{CCLM17} is
repositioned as optimising a different object (pair-correlation
kernels, not window profiles) rather than removed. Operational
note: the verifier's final confirmation run died silently at [D]
n=6 and the agent sat dormant 8 h waiting for an exit event that
never fired (caught by Fredrik's "den har varit väldigt länge på
slutvarvet"); the substance was already hand-verified in the
report, and the n=7,8 residue was completed numerically in the main
session — n=7 zero as predicted, n=8 matching to 30 digits. Both
PDFs rebuilt, checker PASS. The night shift is thereby complete:
formalization plan, optimality proof (now verified and in the
article), and the L(1/2) mystery — three for three, plus a proof.

## 2026-08-19 14:16 — v2.4-draft release build: STAGING FROZEN

The release batch is complete and round-3 verified: RS62 citations
quoted from the downloaded source paper (Thm 6 with
E = −1.3325822757, Thm 12 with the x = 113 maximum, Thm 15; the
Mertens +2 cushion now proved with margin, small-x verified
numerically — B.3's pre-publication flag retired), the finite-L
sentence and the self-contained convexity proof in Appendix D's
remark, the formalization-campaign pointer in the methodology, the
three river tables set raggedright (rivers confirmed gone in A/B
renders; underfull warnings 100→31 / 38→6), the package Table 1
cross-referenced to Article Table 4, and the v2.4/v7-sync scope
note. Round 3 found one blocker (RS62's 4 extra bibliography lines
re-orphaned the address block) and two cosmetics — fixed by
trimming the RS62 annotation (bibliography + address rejoined on
p. 55) and tightening the package scope note (widow page filled);
the ~3.9in white before the unbreakable D.6 block is accepted as
raggedbottom cost. Zero overfull hboxes, one 3.4pt vbox residue,
bbox scan clean, checker PASS. Build id 2db8d38, release commit
9a0aa84. Staging (scratchpad/zenodo-v4): family-theorem-v2.4.pdf
(088895ad…), review-package-v7sync.pdf (ec614368…),
snapshot-9a0aa84.tar.gz (4086a0da…, copy on the Desktop). STAGING
IS NOW FROZEN — no further edits until the Zenodo publish decision.

## 2026-08-19 20:02 — v2.4 staging RE-FROZEN after the TOC fix

Fredrik caught the table of contents breaking across pages 2–3
(numbered sections in the tail of the extended-summary page,
appendices orphaned atop §1's page). Fix: the TOC now has its own
page (p. 3, article 56 pp) — and the render check exposed a bonus
defect, "Notes on the two primary sources" listed TWICE in the TOC:
an amsart quirk (its \section* auto-writes a TOC entry) had turned
the manual \addcontentsline into a duplicate; removed. Verified:
single entry, TOC whole on one page, §1 opens p. 4, References +
address intact on p. 56, checker PASS. Staging re-frozen: content
commit c9eb92c, release commit 6658d81, PDFs 890bf01e…/46f3adfd…,
snapshot 4d9d4a70… (Desktop copy refreshed — old tarball removed).

## 2026-08-19 20:40 — Full-review v2.2 applied selectively; v2.4 staging RE-FROZEN (final)

The most mature external review yet (pruzelius_v2_2_full_review.pdf,
archived; verdict "no new decisive contradiction… moved from obvious
internal gaps to specialist-verification risk") — reviewed
critically per standing policy. Roughly a third was already done in
2.3–2.4 (abstract split, table rivers, low-lying terminology,
bibliography essays, TOC, R1 inlining, first archaeology pass) —
verified against the current build, not assumed. REJECTED with
reasoning: its §4.2 demand to replace "We outline a proof" with "We
prove" — the review's own §3 concedes load-bearing archimedean
estimates still live in repository appendices, so "outline" is the
honest verb until the submission edition's P0 inlining; the review
contradicts itself and our wording stands. APPLIED (four items,
each independently verified first): (1) hyperref + numbered
bookmarks in both documents (the no-outline claim verified true by
object inspection; now 18/15 bookmarks, zero reflow); (2) the
ratio-of-aggregated-counts normalization clause in the abstract
(risk E); (3) "local zero-counting" terminology where the bound is
N_χ(t,t+1) ≪ log(q(t+3)) — Part II's genuine σ-density wall keeps
the term zero-density; (4) THE BIG ONE: the
Garunkštis–Paliulionytė row resolved from the FULL TEXT — Hrčak's
bot-check passed manually by Fredrik (never by Claude), the paper
read on screen: Thm 1.1 unconditional pair correlation for a single
fixed primitive χ uniform for 1 < q ≤ log T (T ≥ e^q!), Thm 1.2's
61.7% simple conditional on zero-location hypotheses with
q ≤ √(log T), on-line not addressed. The Table-3 row now quotes the
theorems, the exclusion note records the verification, and the
empty-cell claim rests on sourced placements for EVERY row —
literature-fixed-modulus.md addendum written. The review's
strategic core (a 35–40 pp submission edition; Part II to a
companion note) matches the v17 advice and Fredrik's parked split
decision, and is queued as the next major work package rather than
applied to the audit edition. Staging RE-FROZEN: content 7abbbcb,
release deff238, PDFs c28e3f8a…/cefa934f…, snapshot 1393ea2d…
(Desktop copy refreshed).

## 2026-08-19 21:15 — Hua–Yang integrated; the mesoscopic neighbor and the race

The v2.4 full-review's most consequential item survived source
verification spectacularly: Hua–Yang, arXiv:2608.16034 (posted 17
August 03:01 UTC — hours BEFORE our first Zenodo deposit), proves
unconditionally the exact Montgomery–Taylor pair 0.6725007…/
0.8362503… for the SAME family (q−2 nonprincipal characters mod a
growing prime, unweighted) with the SAME certificate layer (Gabor
compression of Weil's form, inertia rank–trace, the cos(√2λs)
extremizer — optimality proved), but in SHRINKING windows
((log q)^{−α}, 2(log q)^{−α}] — mesoscopic height → 0, on the
opposite side of T ≍ 1 from our polylog windows. Fable deep read
(hua-yang-assessment.md; PDF archived, md5 88bfe0c2…): SCOOP NO —
nothing reaches any T → ∞ window, our cell appears in their intro
only as the source campaign's uncarried-out remark; their prime side
is essentially trivial at shrinking height (the four congruence
classes appear but reduce to a height-independent phase bound; no
analogue of Lemma 4.4's weights); they never take λ = λ(q). RACE
moderate-real: fast two-author team (Nanjing; posted 4–7 days after
the manuscripts they cite), pipeline largely regime-portable, and
they cite the Anthropic manuscripts but NOT AF26. Integrated into
the article: Table-3 row, a full comparison note after the GP note,
an extended-summary pointer, and the HY26 bibitem; empty-cell claim
unchanged (their cell is adjacent, small-height side) and now
flanked by sourced neighbors on BOTH sides. Eight of their
techniques flagged as worth learning (PLAN box), the
fixed-λ-then-sup trick queued for comparison against our Appendix D
endgame. Strategic consequence, stated plainly: publish v2.4 NOW.

## 2026-08-19 21:16 — v2.4 staging FROZEN, third and final

Article now 58 pp with the Hua–Yang integration. Staging: content
b4931ab, release 5d18381, family-theorem-v2.4.pdf (8403ce0a…),
review-package-v7sync.pdf (0fe2ba1a…), snapshot-5d18381.tar.gz
(Desktop copy refreshed; snapshot = the tree of the named commit, checksum recorded outside it: 2880dcc06e207397a7cf7b830e0987e5). FROZEN.

## 2026-08-19 21:35 — Follow-up review: both prior findings verified FIXED; two presentation fixes; FINAL freeze

The follow-up review (build b4931ab; archived) confirms the case-(iv)
weight repair ("exactly the repair the earlier review required… no
longer an unresolved local gap") and the Hua–Yang placement
("accurate… correctly shifts the novelty burden toward the
growing-height prime-side analysis"), and found no new fatal
contradiction. Its two fresh findings, both verified against the
build before touching anything: (1) Table 3's column header read
"simple & on-line" while every parenthetical in the column —
including our own 5/6 — is an all-distinct figure; header now says
"simple & on-line (all-distinct)". (2) The Hua–Yang addition had
pushed the author-contact block onto a page-58 orphan; contact
moved to a title-page \thanks (robust against future bibliography
growth), the end-matter address block removed — the article is 57
pages and ends with the bibliography. REJECTED for the third time,
same self-contradiction: "We outline" → "We prove" (the review's
own P0 still demands inlining of load-bearing repository-only
steps; outline remains the honest verb until the submission
edition). Checker PASS.

## 2026-08-19 21:53 — Zenodo Version 2.4-draft PUBLISHED: doi:10.5281/zenodo.22017832

The release is live (published 19 August 2026; the concept DOI
10.5281/zenodo.21980224 now resolves to it; versions 2.1 → 2.3 →
2.3.1 → 2.4 in the public history). All three files md5-verified
against the frozen staging before publication (0d423150…/16a367cd…/
bbea7132…). The description leads with the theorem and its
normalization clause, the Appendix-D optimality proof, the RS62
sourcing, and the Hua–Yang mesoscopic neighbor — the record now
tells the whole 48-hour story: the polylog-window family theorem,
timestamped, with its closest competitor cited three days after
that competitor appeared. What rode in this release beyond 2.3.1:
the verified MT-optimality proof, the T-range robustness theorem
form, the process-narration cleanup, the presentation overhaul (TOC,
bookmarks, numbered tables, zero overfull lines), the
referee-vocabulary honesty pass, three external reviews' surviving
findings (case-(iv) O(1) weight display, Table-3 semantics, GP row
from full text, Sono JNT citation, released-not-published sweep),
and the night shift's science. Remaining rails: arXiv endorsement
(code walk-through queued), the submission edition (boxed, gated),
the morning watch (five threads, daily 09:00).

## 2026-08-19 22:08 — arXiv submission started; endorsement code obtained; Kurlberg draft ready

The arXiv submission (id 7970779, math.NT primary) is formally
started: Fredrik logged in and personally accepted the Submission
Agreement, certified the contact block, chose authorship and the
arXiv perpetual non-exclusive license (journal-safest; the CC BY
open-access copy lives on Zenodo), and selected Mathematics/Number
Theory. The endorsement gate triggered as designed and issued the
unique code IMYC8R (also emailed to fredrik@pruzelius.se). Endorser
requirements (4 math papers, 3 months–5 years old) are met by
Kurlberg, Södergren and Alpöge alike. A short code-mail is drafted
in Kurlberg's existing thread (draft r-3379631052088696324) — the
code, the endorse.php link, arXiv's own scope note (seriousness,
not correctness), a v2.4 status update including the Hua–Yang
neighbor, and the Lean-campaign scoping his own
recommendation prompted. Fredrik sends. The submission itself can
proceed to file upload the moment an endorsement lands; the
tex-source arXiv-compatibility check is queued.

## 2026-08-19 22:16 — Kurlberg endorsement mail sent; Hua–Yang letter drafted

Fredrik sent the endorsement-code mail (direct link added after
arXiv's own notification email arrived — with the traditional
mojibake in the name, PrÃ¼zelius, which lives in arXiv's mail
pipeline and nowhere in our documents). A letter to Hua and Yang is
drafted (letters/hua-yang-letter.md, Gmail draft): congratulations
with three named techniques, the AF26 reference their list is
missing (pure courtesy), the polylog-cell fact with the DOI and the
complementarity reading (their window shrinks, ours grows, neither
contains the other), plain AI disclosure, and an invitation to read
adversarially. Fredrik decides on sending.

## 2026-08-19 22:25 — Advice letter to Kimmo Eriksson drafted

An advice letter to Kimmo Eriksson (MDU), one of Fredrik's teachers
at KTH in the 1990s: advice on the way in and pointers to the Swedish
number-theory network, with the open process archive offered; not an
endorsement request. Address from the MDU staff page. Draft only.

## 2026-08-19 22:40 — ALL IN: three letters sent; the watch now covers the whole field

Fredrik sent all three drafts tonight: (1) the erratum note to
Alpöge — four confirmed prose errata, each already correct in their
own Lean; verified first that arXiv:2608.13637 is still [v1], so
every finding remains live and the note lands as news; (2) the
Hua–Yang letter — congratulations with named techniques, the AF26
reference their list is missing, the polylog flag with DOI and the
complementarity reading, plain AI disclosure, adversarial
invitation; (3) the Kimmo Eriksson letter — D-91 former student,
advice ask on the way into the community, and the
cultural-evolution hook with the open process archive offered as
study material. All three carry clickable links (plain-text URLs by
deliberate choice: academic norm, auto-linking clients, spam-filter
safety). Earlier tonight: the Kurlberg endorsement-code mail (direct
link IMYC8R). The daily 09:00 watch is upgraded to all eight
recipients across nine threads, with endorsement confirmation
flagged as top priority (submission 7970779 proceeds the moment it
lands). Scoreboard at end of day: Zenodo v2.4 live, arXiv submission
staged behind one click that is no longer ours, eight researchers
holding the DOI, three neighboring results mapped and cited, and
the audit trail public to the last comma.

## 2026-08-19 23:01 — Kimmo Eriksson replied within 20 minutes: a friendly no

Not his branch of mathematics, mostly a social scientist these days,
and his AI research concerns norms for private use rather than
professional impact — no pointers offered. Struck from the watch
(routine updated). Our remaining paths are unchanged: Kurlberg's
endorsement click, Södergren for the Swedish NT network, and the six
letters in flight.

## 2026-08-19 23:08 — THE LEAN CAMPAIGN OPENS: night shift on week-one

The formalization campaign's gate — expert feedback pointing at
where formalization does most good — was satisfied by its very
first sample: Kurlberg's only substantive advice was that the work
should be formalized in Lean, and Fredrik lifted the parking tonight. Two
Fable agents launched on the plan's week-one list: (1) the vendoring
step (ZetaGap/Upstream/ from zeta-23-lean v1.0 with Apache
attribution, taking the rank–trace/inertia layer and rhoTwo/strip
machinery, deliberately leaving their polynomial psi envelope
behind) + W5, the rank–trace certificate as vendoring acceptance
test; (2) W3, gevrey_optimize — the scalar optimization core of the
campaign's hardest node (Z12), isolated from all Fourier content.
No-sorry discipline: resisting subgoals become named
hypothesis-lemmas, never sorry. The full campaign remains a
weeks-scale rhythm (~240 sessions central estimate; first target
the hypothesis-bundled Theorem 1.1 at ~55%); tonight is the opening
move, chosen for maximal de-risking per session.

## 2026-08-19 23:31 — Lean night shift complete: vendoring + W5 + W3, all sorry-free

Both agents landed green, and the main session re-verified the build
itself (lake build, 8 726 jobs; the intentional FamilyTheorem sorry
grep-confirmed as the tree's only one). (1) VENDORING: 18 files,
4 272 lines, ~350 declarations from zeta-23-lean v1.0 into
ZetaGap/Upstream/ — pins verified byte-identical (zero compat work),
FromPNTPlus-style provenance headers + NOTICE, and the poisonous
polynomial ψ-envelope deliberately left behind (its theorems absent
from our tree; one surgical import rewrite documented; warning block
for future sessions). (2) W5: ranktrace_certificate + distinct +
a-fortiori branches proved on the plan's exact signature from
vendored rank_trace_ineq_two — the vendoring acceptance test passed
on first contact. (3) W3: gevrey_optimize — and the campaign's first
real mathematical finding: THE PLAN'S SKETCHED SIGNATURE WAS FALSE
(a pure stretched-exponential RHS fails at large s; Stirling's lower
bound forces a √s factor). The agent proved the corrected form with
polynomial prefactor (1+s), which cancels exactly against the
article's A.2/A.3 and reproduces C_ϱ = 2e^{9/2}/I_b verbatim —
week-one's question answered: c_ϱ = 2/3 is comfortable (~5×
margin), not tight. Axiom footprint of all new theorems: [propext,
Classical.choice, Quot.sound]. The plan's W3 section carries a
dated correction note. Repo: 3 243 → ~7 800 Lean lines; own
theorems 70 → 75 (73 + the two W3 supports). Style-linter header
warnings on vendored/root-imported files left as-is (matches
existing convention; silencing would itself be a recorded
modification). Next shift: W1 (R5 weight → closes lem:offdiag), W2
(FamilyInputsBounded), W4 (Bbar_sq_le).

## 2026-08-20 00:47 — WEEK ONE COMPLETE IN ONE NIGHT: all five campaign items proved

The second wave landed clean: W1 (InnerIntegralWeight — the (R5)
oscillatory weights proved from the elementary core bound, plus
three of Lemma 4.4's four classes combined END-TO-END with the
proved counting layer in lemma44_weighted_total; case (ii)'s
weighted form deferred as reindexing glue), W2 (FamilyInputsBounded
— the λ(q)-uniformity bundle with q-freeness explicit in the types,
assembly proved; the five upstream inhabitants transcribed verbatim
and left as statement-carrying Props for M3, since none was in the
M0 vendoring set), and W4 (Bbar_sq_le — Lemma F(iv)'s B̄² ≤ 0.229 l²
at the article's exact constants, built on the machine-proved
decoupling identity, with the o(1) made an explicit and provably
STRUCTURAL threshold l ≥ 4000, plus one honestly isolated
hypothesis: the archimedean Γ'/Γ display, wired nowhere yet since ν
is abstract). Main-session build audit: lake build green (8 729
jobs), exactly one sorry in the tree (the intentional main-theorem
specification), eight imports in the root. Week-one scoreboard:
vendoring + W5 + W3 + W1 + W2 + W4 — five items budgeted at five
sessions, delivered in one night by five Fable agents — and THREE
of the plan's five sketches were exposed as false at kernel contact
(W3's pure exponential, W1's m = n corner, W2's flat Chebyshev
constant), each corrected to the true form that cancels against the
article. The campaign's thesis proved itself on night one: the plan
lies where the kernel cannot. Follow-up queue in the plan: M3
vendoring set, finsum/tsum bridge, case-(ii) reindexing, parity
blocks session, hstirling discharge, softer-constant corollary.

## 2026-08-22 23:29 — First external readings arrive; a stale pointer caught before it cost a referee a week

**Two real replies, one of them the first human eyes on the argument.**

**Xiufan Yang (Hua–Yang, arXiv:2608.16034), 22 Aug 15:34.** They have
given the manuscript a first reading. Paraphrased (private mail is not
quoted in this log, per the 23 Aug redaction rule): on a first reading
they saw no obvious structural problem; they regard the two regimes as
naturally complementary; they will take the Alpöge–Furman reference we
pointed out into account in a future revision; and they are open to
staying in contact.

Recorded with the qualification Yang himself makes: a first reading is
NOT a verification, and he recommends independent checking by further
analytic number theorists, particularly of the uniform estimates and
the analytic inputs to the certificate layer. The manuscript remains
unrefereed. What changed today is that a competent human read it and
nothing jumped out — the weakest possible positive signal, but the
first one from outside.

**Anders Södergren (Chalmers), 21 Aug 21:29.** Will read properly and
come back at the start of the week of 24 Aug. Low-lying zeros in
families is his home ground.

**Kimmo Eriksson (MDU), 19 Aug.** Friendly no — wrong branch, is a
social scientist now, no pointers. Struck from the watch.

**Kurlberg:** endorsement still unanswered since the code went out
19 Aug. Corrected a misreport in session: his 17 Aug reply predates
the endorsement ask and says nothing about it. "Has replied" is not
"has agreed" — the distinction now written down so it cannot be
compressed again.

### The stale pointer (Fredrik's catch)

Fredrik asked whether Södergren should be told not to read the version
he was sent. He should. Verified against Zenodo today:

- `doi:10.5281/zenodo.21980225` is NOT the concept DOI. It is a pinned
  version DOI resolving to the first deposit (v2.1, 17 Aug), still
  carrying the pre-18-August title; the record shows "There is a newer
  version of the record available".
- The concept DOI is `10.5281/zenodo.21980224` → v2.4-draft (57 pp,
  19 Aug, snapshot ed2c6ce).

Södergren's 17 Aug letter carried BOTH stale pointers: attachments at
v2.2-draft (build 797416d) and the pinned link to v2.1. Since he has
not started reading, the correction lands at the only moment it saves
work instead of wasting it.

Worse, the pinned DOI was baked into the artifact itself:
`latex/family-theorem.tex` \thanks called it "concept DOI ... resolves
to the latest deposited version" — a false claim shipped in every PDF
anyone has been sent — and `README.md` pointed at the frozen v2.1
record. Both corrected to 10.5281/zenodo.21980224; the README deposit
section now distinguishes concept DOI from the per-version DOIs
(21980225 / 21986495 / 22017832) explicitly. Consistency checker PASS
(0 failures, 39 warnings — unchanged set). The shipped
`latex/family-theorem.pdf` still displays the old DOI until the next
build; that is a release decision, deliberately not taken here.

Letter drafted (`letters/sodergren-version-note.md`, Gmail draft
r-5168600523423716100): the correction, the canonical link, and the
four v2.2→v2.4 changes that bear on a referee's reading (case-(iv)
O(1) weight, Appendix D optimality proof, Hua–Yang comparison,
citation precision). No attachments, deliberately — the whole point is
to replace two competing pointers with one.

**Lesson, recorded:** a version DOI and a concept DOI differ by one
digit here, and we asserted the wrong one in the manuscript's own
front matter for five days. Any outward-facing identifier gets
resolved and eyeballed before it ships, not assumed from the number
next to it.

## 2026-08-23 00:23 — NIGHT SHIFT: the height axis mapped; floor drops half a power (verified); my wall refuted in our favor

Fredrik's question at midnight: "deras pekar öster och vårt norr — kanske
vi kan se om vi har en väg uppåt?" Answer after one night: yes, half a
power, with both repairs surviving hostile review; and the two remaining
walls are now named theorems-to-be rather than vibes. Everything in
`experiment-height-axis/` (INVENTORY, BRIEF-V1/V2, VERDICT-V1/V2,
WHOLE-ARTICLE-SCAN, MAP, numerics); nothing touches latex/.

**Phase 0 (inventory).** The ceiling (log q)^A is convention (A5 tolerates
log T = o(log q/(loglog q)^2)). The floor is exactly two independent terms
at (log q)^2: F1 = Lemma 4.4's standalone (log qX)^3 against budget Tl;
F2 = the Gevrey margin D0 ~ l^2 (strip factor X^{1/2} vs envelope decay).
Third place is a full power lower. Two hermetic briefs written (house
blind-protocol style), two fresh Fable referees spawned with REFUTE stance.

**F1 verdict (V1): CONFIRMED as restatement.** In the endgame the proof's
own output is C_b(log q)^{5/2} (CS step), not the displayed 8(log q)^3;
cases (i)-(iii) emptiness re-derived exactly; every hidden T-dependence
checked at the lower end (all inequalities point the right way; A5
threshold *easier* at (log q)^{3/2}). The printed display genuinely pins
2+eps — the improvement is a restatement, and the referee correctly
flagged that B1 alone is stranded by the buffer 4D0/T (that is F2's job).
Numerics: the actual object W(q) is FLAT ~= 2.4 from q = 10^3 to 3*10^6 —
reality is O(1), CS delivers (log q)^{5/2}, the display said (log q)^3.
Lean note: lemma44_total collects the crude (iv); the sharp lemma exists
unwired.

**F2 verdict (V2): my Ingham proposal survives with corrections — and my
Beurling wall is REFUTED, in our favor.** The referee (who first validated
their model by reproducing our exact A7 roots 10^169.45/10^77.14) found:
(a) the j>T split fails as written at small eps0 (repair supplied);
(b) honest Ingham constants c_I = 0.3897, C_I = 2e give D0 from an
implicit equation, beating l^2 only for l >~ 400; (c) A7's monster
threshold was C_rho^2 = 6.56e8 all along — the swap drops q0 from 10^78
to ~10^40; and (d) — the night's most striking find — the log-integral
theorem constrains only FIXED decay shapes: a q-dependent K-BOX window
(ceil(wD0/e) equal boxes) achieves LINEAR D0 ~ l with a matching lower
bound D0 >= L/100 from the same theorem. True wall: D0 ~ L, two-sided.
My proposed wall at l*log l does not exist. One honest caveat found by
the main session's whole-article scan: the K-box has ||phi''||_1 ~ sqrt(L)
against the source's O(1) hypothesis — consumer audit required before
adoption; the Ingham window passes every hypothesis as-is (log-concavity
=> unimodal, C^infty, ||phi''||_1 = O(1)).

**Combined (both referees, complementary by construction): the theorem's
floor moves to T >= (log q)^{3/2+eps}** — binding term now the CS step of
case (iv). The map (MAP.md): Wall 1 at 3/2 = CS/equidistribution of
inverses (Fouvry-Michel-type technology applies, X > q^{3/4}; open);
Wall 2 at T ~ log q = the linear-D0 wall, certified to rest on exactly
three structural features, and breakable only by zero-density deletion —
which is precisely Hua-Yang's SS3 mechanism at |t| <= 1. The concrete
joint object with Hua-Yang, if collaboration ever happens: shells at
intermediate heights. Integration queue boxed in PLAN.md SS A+.

Checker PASS throughout. Standing rules held: article untouched, all
mathematics candidate-until-verified, and the one piece that failed
verification (my wall) is recorded as refuted with the referee's
counter-construction. Sessions are expendable; the map is not.

## 2026-08-23 00:27 — Morning delivery armed

One-shot cloud routine trig_01W75NEQj4TQ8Qm1AgdLeV9h fires 07:00 CEST:
two emails to fredrik@pruzelius.se only (serious report + a
read-aloud version), full text embedded in the routine prompt,
draft-fallback on send failure. Sending to Fredrik himself was explicitly
ordered by Fredrik before sleep ("skicka en statusrapport kl. 07:00 …
skicka två versioner"); the draft-only rule concerns external recipients
and remains untouched. Night shift closed. Open at daybreak: the Yang
reply (now with the map behind it), Södergren's version-note draft
(r-5168600523423716100, unsent), Kurlberg endorsement watch, and the §A+
integration queue.

## 2026-08-23 07:23 — Södergren correction SENT (by Fredrik, 22/8 21:31); version decision boxed

Fredrik sent the version correction to Södergren already on the evening of
22 Aug, 21:31 — before the night shift ran — heavily shortened from the
draft: no change list, no apology, just "the version you received is old"
plus the concept DOI and what lives there. Sent text recorded verbatim in
letters/sodergren-version-note.md; the fuller unsent draft preserved below
it. Södergren now has the correct pointer before he starts reading (his
stated start: early week of 24/8).

Morning decisions (Fredrik, over coffee): HOLD v2.4 frozen while
Södergren/Yang read — the height-axis result integrates in the next
version together with the queued Lean-inventory update; boxed as
[DECISION] in PLAN-HUMAN with the race note and the one-line-changelog
mitigation. The 07:00 report routine fired on time (both mails delivered
07:01, send not draft, per Fredrik's explicit pre-sleep instruction;
verified in the run log).

## 2026-08-23 07:48 — Pre-integration package verified; TAIL-REWRITE through two hostile rounds; staging for Zenodo 2.4.1

Morning decisions (Fredrik): v2.4 stays frozen; the height-axis result
integrates in the next manuscript version; timestamp TODAY via a
repository-only Zenodo version (2.4.1-draft, same PDFs, new snapshot);
the Yang reply (drafted, letters/yang-reply.md, Gmail
r7524182917565184868) is sent after the 2.4.1 deposit.
Sodergren correction was sent by Fredrik 22/8 21:31 (shortened; recorded).

The pre-integration package, all three tracks landed:

1. **Lean**: `lemma44_total_sharp` — the sharp case (iv) wired into a
   collected Lemma 4.4 (all four classes, sharp (i) and (iv), the
   min(T,·)-windowed (iii)); green on the FIRST build, 8729 jobs,
   0 errors, 1 intentional sorry. Honesty note added to the crude
   total's docstring.
2. **PHIPP-AUDIT** (Opus agent, 38 tool uses): NO consumer of
   ||phi''||_1 anywhere (source, AF26, article) needs O(1) — 14 sites,
   tightest margin 2.5 spare log-powers; the K-box is unblocked on
   smoothness, its real obligation being its own strip envelope. The
   audit also caught and refuted a wrong sweep finding on B.6's c_rho
   (it IS the (phi^2)''-norm) rather than propagating it. Audit itself
   not yet hostilely verified -> [AUDIT-pending] marking downstream.
3. **TAIL-REWRITE** (the real work): envelope-generic tail lemma
   (E1)-(E4) + Ingham and K-box instantiations. v1 was REFUTED in part
   by the hostile referee — the far block carried ONE factor of e^{-Phi}
   where the suppression needs TWO; fix = (A6'') Phi(T) >= 2Phi(D0),
   the abstraction of the tex's own sqrt(wT) >= 2sqrt(wD0). v2 applied
   the full 7-item edit list; the delta round CONFIRMED §2 outright and
   §3 conditionally, found the (A6'') factor 2.2 must be 2.4
   (kappa* ~ 2.33), the psi-ratio crossing at 80 not 65, and resolved
   the apparent A3 conflict (a := L^{-1} int phi^2, tex:220; our windows
   give a >= 1 - 4w/L, so A3 = L >= 8w). v2.1 applies all five. Net
   mathematical state: the envelope-generic lemma is verified, the K-box
   delivers linear D0 with tail demand exactly T >= e*D0 ~ 2.7*D0, and
   the theorem floor stays (log q)^{3/2+eps} set by case (iv).

Lesson re-learned twice in one night: my own fast derivations averaged
one real error each (the wall, the far block) — and the protocol caught
both. The referee's fixes were in each case the article's own mechanism,
abstracted. Checker PASS. Next: tarball at this commit, STAGING FREEZE,
Zenodo 2.4.1 with Fredrik at Publish, then the Yang letter.

## 2026-08-23 11:28 — ALL GATES CLOSED: the pre-integration package is verified end to end

The audit's own hostile verification returned AUDIT-SOUND-WITH-GAPS
(fresh Fable referee, 34 tool uses): twelve of the fourteen sites
re-checked independently against the source PDF, AF26 and the tex —
every quotation verbatim-accurate, every recomputed margin as stated,
the R1 sweep-refutation confirmed (c_rho/w >= ||(phi^2)''||_1 exactly),
the "Prop 4.2 not used" claim confirmed (C_1 appears once, naming the
discarded input), and the missed-consumer hunt over both PDFs and the
full tex found nothing beyond a c_rho = o(T*Psi_0) triviality. Two real
gaps, both folded into the integration checklist: (1) the main-term
functional a, b, J -> H(lambda) must be recomputed for any new window —
O(w/L)-trivial for OUR flat-top K-box but must be printed; (2) tex:3453
still carries a residual Gevrey-envelope sentence in B.6 for the K-box
edition. Verifier also reproduced the article's A7 thresholds to the
second decimal from its own model before trusting its solves.

Separately, the [V2-pending] debt was paid in-repo this morning
(v2_pending_check.py): c_I = 0.3897 with margin 2.6-6.1 on x <= 1e8;
A7-analogue roots at the v2.1 constants: Ingham 10^74.2/10^32.0, K-box
10^62.8/10^25.2 against the article's 10^169.45/10^77.14.

STATE: every mathematical claim in experiment-height-axis/ now carries a
hostile-verification verdict, and every numeral an in-repo computation.
The theorem-improvement package (floor (log q)^{3/2+eps}, linear-D0
window, restated Lemma 4.4) is integration-ready; integration itself
stays frozen pending the expert round, per the boxed decision. Running:
the Wall-1 exploration (Kloosterman route below 3/2). Staging for Zenodo
2.4.1 frozen at bdb9af1 (the audit-verification lands in the NEXT
deposit; the audit itself is in this one).

## 2026-08-23 11:52 — WALL 1 HAS FALLEN: Proposition W1 verified; the floor drops to (log q)^{1+eps}

Fredrik's "mer matte!" this morning sent a Fable explorer at the CS wall
(the (log q)^{3/2} barrier from case (iv)'s Cauchy-Schwarz). It came back
with Proposition W1 — S = sum Lambda(m)m^{-1/2}r(m)^{-1/2} <= 17 log q,
uniformly in X < q/2 — via a product-dyadic decomposition: the bottom
m*r < q-1 is empty by the class bound; the lens P <= q(log q)^9 is
divisor-rigid (all pairs divide the polylog-many kq+-1, Nicolas-Robin
beats the sqrt-q margin); the bulk falls to classical double completion
with Weil. No Fouvry-Michel, no bilinear machinery — two citable-grade
imports.

Hostile verification (fresh Fable, 17 tool uses, own referee script now
committed as w1_referee_check.py): **Proposition W1 CONFIRMED**, every
step re-derived from scratch, all twelve numeric cells reproduced and
extended to q = 10^7 with adversarial X; the true constant is sharper,
8+6sqrt2 = 16.49, and the statement strengthens to the absolute
S <= 17 log 2X. The memo's consequence-chain CONSTANTS were refuted —
it dropped the 4pib per-pair weight and the Tl/2pi normalization
(exactly the 8pi/16pi slip class the article documents); corrected:
off-diagonal ~ 210(log q)^2, criterion rate ~ 1.3e3(log q)^{-eps}.
Exponents unaffected. Referee also WEAKENED the contingency: the
Ingham window alone (V2-verified) carries the new floor — the K-box is
optional sharpening. Citation fix: Weil/IK, not Estermann, for prime
modulus. Errata block appended to the memo, dated; MAP revised; PLAN
boxes updated.

**The verified map now reads: floor T >= (log q)^{1+eps} (pending
integration), one wall left (linear D0, Beurling, two-sided), and below
it only the zero-density-deletion frontier shared with Hua-Yang.** In
one day the theorem's window hypothesis moved a full power of log q,
every step of the way through hostile review. The article remains
untouched; the freeze holds; everything is candidate-for-integration
with verdicts attached.

## 2026-08-23 14:47 — Redaction rule adopted: no private-mail quotes, no internal correspondence strategy in the repository

Fredrik's rule, applied retroactively and standing from now on: the
repository records only externally-facing facts about correspondence —
what was sent, and factual paraphrase of what was received. Verbatim
quotes from others' private emails are removed (Yang's 22 Aug reply
paraphrased; two Kurlberg quotations paraphrased), and internal
deliberations about what to reveal in outgoing letters are not
recorded (the send-strategy section of letters/yang-reply.md removed).
Rationale: the repository snapshot is publicly deposited; private
correspondence is quoted publicly only with consent, and internal
negotiation strategy has no place in a public record. The mathematical
adversarial-review record (VERDICT files) is unaffected — it concerns
our own work, not correspondence.

## 2026-08-23 16:25 — v2.4.1-draft built; third-party PDFs excluded from public snapshots (best practice); final staging

The manuscript PDF is rebuilt as 2.4.1-draft (build ae5170f, 57 pp):
the only changes against 2.4-draft are the version stamp and the
title-page deposit note, which now cites the concept DOI
10.5281/zenodo.21980224 — the 2.4 PDF cited the pinned version DOI and
mislabeled it "concept" (caught 22 Aug during the Södergren pointer
cleanup). No mathematical changes; the review package is byte-identical
to the published v7sync and is staged as those exact bytes. Release
dance followed: content commit ae5170f, id-bump fa1c621, tectonic on
both documents, checker PASS, title-page markers verified inside the
built PDF (2.4.1-draft / ae5170f / 21980224 present, 21980225 absent).

Redistribution policy corrected on Fredrik's "vi vill göra rätt":
third-party PDFs (Alpöge–Furman, Hua–Yang, the three Anthropic files)
are now export-ignored from public snapshots — arXiv's default license
grants arXiv, not third parties, distribution rights. They remain in
the local repository; external-review/THIRD-PARTY-MANIFEST.md records
URL + md5 so the audit trail keeps exact-file provenance. Past deposits
(v2.1–2.4) keep the precedent files; policy is fix-forward, respond
promptly if any rights holder objects.

Deposit purpose: a public dated record of the wall, the windows, the
restated Lemma 4.4, Proposition W1 and the (log q)^{1+ε} map.

## 2026-08-23 16:26 — Redistribution decision: fix-forward (Fredrik)

Old deposits (v2.1–v2.4) keep their files; we respond promptly if any
rights holder objects. All snapshots from 2.4.1 on exclude third-party
PDFs per the export-ignore policy. Staging final at snapshot 1b01136.

## 2026-08-23 18:30 — External adversarial review round CLOSED: two manuscript repairs, verified, built into 2.4.1

The OpenAI adversarial review of 2.4.1 (run by Fredrik from our
archived prompt; PDF + critique in external-review/) found two genuine
manuscript defects, both CONFIRMED by our own source-verification
before acceptance (house rule: nothing applied unverified):

- FINDING A (major): Step 4 of lem:ranktrace and the assembly charge
  asserted the tail transfer per character with
  ||E_chi||_1(1+||G_chi||_F) declared (log q)^{-K}-small — a
  quantifier error: no per-character polylog bound on ||G_chi||_F
  exists or could exist (an off-line zero high in the strip gives
  power-of-q; excluding it is the theorem's CONCLUSION). Repaired to
  the averaged transfer: certificate on A_chi per character, average,
  then Cauchy-Schwarz against the (R1)-(R6) second moment
  (O(theta_0 sqrt(Tl)) = o(1)). Theorem and constants unchanged.
- FINDING B: B.6's interchange sentence used a false global pointwise
  bound |nu| <= l + 4 sqrt X (the archimedean term grows
  logarithmically — as the same paragraph says two sentences later).
  Repaired to the true l + sqrt X + log(2+|tau|/T) bound with the
  envelope integrability argument.

The repairs were then themselves hostilely verified (fresh Fable:
polarization both directions, Schatten norms, acyclicity of the
(R1)-(R6) dependency traced input by input, sign-by-sign assembly
chain, B.6 dominating function exhibited, errata notes diffed against
git): SOUND-WITH-EDITS — two edits applied (theta_0 formally defined
in cor:tail as the chi-free RHS of lem:tail; second-moment citation
corrected to the (R1)-(R6) collection at both sites). Checker PASS
throughout; lemRT mirror untouched.

Release: content bd5d40e, id-bump follows, v2.4.1-draft PDFs rebuilt
(57 pp). The Lemma 4.4 endgame PASS in the external review
independently corroborates VERDICT-V1's (log q)^{5/2} computation —
the second external corroboration of the height-axis work in one day.
Process note: prompt -> external attack -> source-verified acceptance
-> repair -> hostile verification of the repair -> release, inside
seven hours.

## 2026-08-23 19:51 — Round-2 external review closed: repairs PASS, W1 third-verified, package resynced to v8-sync

Fredrik's call to review BEFORE the Zenodo timestamp paid for itself.
Round 2 (6 pp, archived with critique): the two round-1 repairs PASS
by external re-derivation (polarization direction, family CS,
(R1)-(R6) acyclicity, theta_0 uniformity, B.6 dominating integral);
Proposition W1 PASSES a full from-scratch re-derivation — exact
constant 8+6sqrt2 recovered, degenerate Kloosterman frequency
evaluated directly, both imports checked against Nicolas-Robin 1983
and IK Thm 11.11 — its THIRD independent verification; the Ingham
certificate and K-box arithmetic PASS with all constants reproduced.

Four findings, all source-verified by us before acceptance, all
applied: (1) a real finite-range defect in TAIL-REWRITE's generic far
block (5j fails for 5/3 < T < 2; reproduced numerically; repaired to
6j with C4 -> C4 + log(6/5)C5); (2) W1's errata constant rounded up
to 39.41; (3) the barrier's LOWER-bound derivation, which lived only
in a session report, is now written out in VERDICT-V2's addendum
(Levinson-Cartwright at z = i, TV = 2, suppression cost on [D0,2D0])
and the overclaiming "minimal set" wording weakened to the
argument-relative form in VERDICT-V2 and MAP; (4) — the round's best
catch — the review package's architecture item (3) still stated the
round-1 BROKEN per-character certificate: repaired to the averaged
transfer with provenance note, B.6 growth bound mirrored, Question 5
re-prioritized, scope note added, package rebuilt as v8-sync (20 pp).
Checker PASS throughout; lemRT mirror untouched by construction.

Score after two external rounds: 2 manuscript defects + 4
secondary-document defects found, all verified, all repaired, all
repairs externally or hostilely re-verified; zero rejected findings;
zero theorem-level breaks. The one item awaiting first independent
audit: the wall's lower-bound derivation (next round, task 1).

## 2026-08-23 20:23 — Fredrik's extra hour: pre-deposit audit catches four more, including two false steps in the wall derivation and a self-contradicting deposit description

Fredrik offered one more hour before Publish; it was the right call
for the third time today. One hostile Fable audit (four targets) plus
a manual presentation pass over the rendered PDFs produced:

- **Wall lower bound (the one never-audited claim): SOUND-WITH-EDITS.**
  The constant L/(8pi(2w+1)+24) survives, but two displayed steps were
  false as written: the log+ integral is 3.152, not <= 3 (conclusion
  survives with slack 0.80, now shown), and the ONE-sided suppression
  cost never reaches L/(8D0) — arctan(2D) - arctan(D) < 1/(2D) for
  every D >= 1; the referee's repair uses evenness (phihat real even,
  suppression on BOTH sides, 1/(1+t^2) >= 1/(2t^2)) and restores the
  constant exactly. Hypotheses tightened (phi = 1 on the plateau;
  L >= 4 cited — L >= 8w alone does not give L - 4w >= log 2); the
  Poisson-Nevanlinna representation now cited properly (Krein; Boas
  §6.5; Koosis). The audit also confirmed e^{-L/4} is the right
  suppression level against (S). VERDICT-V2 addendum corrected.
- **Far-block 6j repair and package item (3): SOUND** — chain and
  constant propagation re-derived; package prose matches the article's
  repaired Step 4 with no residual per-character assertion.
- **UPLOAD-NOTES: DEFECTIVE, would have been pasted into Zenodo** —
  three internal contradictions (a stale "repository-only,
  byte-identical" sentence publicly DENYING the repairs; ae5170f vs
  bd5d40e; a v7sync byte-identity sentence contradicting the v8sync
  file list) and three overclaims ("barrier theorem"/"require"
  against our own weakened wording; "verified" for candidate-status
  material; the (log q)^{1+eps} floor stated without crediting W1 as
  what lifts 3/2 -> 1). Fully rewritten in the honest form.
- **Presentation pass:** the package title page still footed
  "Version 2.4-draft ... 8f15978" under a v8-sync date line — fixed,
  rebuilt (20 pp); manuscript pp. 15/16/44 render clean.

Checker PASS. Every claim in the deposit now carries either an
external PASS, a hostile verdict, or an explicit awaiting-audit flag —
and the description finally says exactly that, no more.

## 2026-08-23 21:55 — Final delta round closed: all three targets sound; edits applied; FINAL staging

The last first-time-audited items came back SOUND-WITH-EDITS, zero
defects: the wall-derivation transcription fully re-derived (the
3.15203... integral recomputed at 30 digits; one "=" corrected to
"<="); the whole 20-page package read line-by-line against bd5d40e
(clean; two banner-accuracy fixes — q >= 5 restored, case-(iv)
"verbatim" honesty-adjusted to "abridged, displays verbatim"); and
the Lean sharp collection verified FAITHFUL term-by-term against the
paper's four cases — with one substantive citation catch: the tex
footnote decorated the CS display with same_sign_pairs_sum_le_sharp
(half a log-power weaker than the display) while the rate-matching
same_sign_pairs_sum_le_sharper (the D2 repair, proved 15/8) was cited
nowhere; the footnote now names both, with the prime-q fiber clause
made explicit. Lean's collection docstrings softened to engine-level
honesty; two Swedish comments anglicized (repo rule); lake build
green, 8729 jobs. Release dance: content 4fe1161, id-bump follows,
both PDFs rebuilt and marker-verified.

Zenodo v5 draft is OPEN in Chrome (record 22071915): version
2.4.1-draft and date set, metadata inherited; description and files
land next. Today's complete verification ledger, for the record:
2 external adversarial rounds, 6 hostile Fable rounds, 1 smoothness
audit + its own verification, 3 independent verifications of W1,
2 manuscript repairs + 4 secondary-document repairs + 1 wall-
derivation correction — every finding source-verified before
acceptance, every repair re-verified after application, and the
final delta round found nothing load-bearing left. The well is dry
short of human referees.

## 2026-08-23 22:14 — Zenodo 2.4.1-draft PUBLISHED: doi:10.5281/zenodo.22071915

The release is live (published 23 August 2026; the concept DOI
10.5281/zenodo.21980224 now resolves to it). Files verified against
the frozen staging by Zenodo's own md5 display before Publish
(manuscript d23b431e..., package 46ac1938..., snapshot da2b6bf
uploaded by Fredrik by drag, 12.3 MB). Flow as always: Claude filled
the form in Chrome (version, date, description prepend + Files
paragraph replacement, two PDFs via the automation's file input —
first time that path worked, both under the 10 MB automation limit);
Fredrik dragged the tarball and clicked Publish.

What this deposit timestamps, in one line each: the two
externally-found-and-repaired manuscript defects with the full repair
chain; the height-axis campaign (floor (log q)^{1+eps} pending
integration, with W1, the window constructions, and the two-sided
barrier); and the new third-party-PDF exclusion policy with its
provenance manifest.

## 2026-08-24 10:16 — Night shift A-D: two landed, two died on the Fable quota; Hua-Yang answer changes the picture

**Delivered and committed.** (B) Integration prep: exact q0 computation
(q0_exact.py) — the plateau binder is W1's bulk constant
39.41/sqrt(log q) against H, improvable for free via the lens exponent
W (queued); paste-ready LaTeX fragments (draft-integration.tex); arXiv
source-readiness memo. (C) ZONE-D-RECON.md: shells at intermediate
heights look feasible for all theta in (0,1) with known technology —
counting survives every theta, a flat deletion level
48 loglog q/log q deletes q/(log q)^5 characters at cost (log q)^-4,
and the V2 wall telescopes to T >> loglog q; the crux is J1, the
(log q)^2 discrepancy between our case-(iv) accounting and Hua-Yang's
for the SAME congruence class. (D) RH-LANDSCAPE.md: 17 grounded
directions, graveyard flags explicit, top-3 by expected value:
function-field laboratory (RH is Weil's theorem there — tests whether
Wall 2 is architectural or arithmetical), symplectic port to quadratic
characters, Riemann-von Mangoldt in Lean.

**Lean (A1) died mid-shift on the Fable quota but its work survived
intact**: the M3 vendoring set (83 Upstream files) and a complete
ParityDecoupling.lean (9 theorems). Verified this morning under Opus:
build green, 8794 jobs, 136 theorems, exactly one intentional sorry.
Committed. Not done: the agent's own formalization-plan pass (sketch
corrections unrecorded), and A2 (kernel-stamping the height-axis
pieces) never started. **The hostile verification of ZONE-D-RECON also
died on quota — that memo is UNVERIFIED and must not be shared.**

**Hua-Yang, 24 Aug 04:38 UTC.** Paraphrased: our height-axis letter
prompted them to re-examine the quantitative range of their own
argument; they say their deletion/certificate framework extends
substantially further than originally stated; they have a revised
version worked out, stated as independent of our height-axis
ingredients; they intend to post it to arXiv first and compare
afterwards. arXiv checked this morning: still v1 (17 Aug), revision
not yet posted.

Assessment, recorded plainly: nothing improper — extending one's own
result is legitimate, and they acknowledge in writing, dated, that our
observation prompted the re-examination. Our position holds: their v1
(17 Aug 03:01 UTC) contains no polylog statement; our first deposit
(17 Aug ~15:30 UTC) does; the whole height-axis package was public on
23 Aug, hours before the letter that described it went out.

## 2026-08-24 23:43 — Paper 3 scoped: the door is not unlocked after all, and that is the night's most valuable finding

Fredrik asked for brainstorming on Paper 3 (the symplectic port).
Two agents: variants + outline, and a deep dive on the prime side —
the question that decides whether the paper exists. Everything in
symplectic/, marked SCOPING ONLY; the start condition (Paper 1 on
arXiv with human eyes behind it) is untouched.

**What ports for free.** Real characters merge Lemma 4.4's four
congruence classes into ONE condition, mn = square. The certificate
layer survives entirely: trace, rank-trace, window theory, and — this
is the substantive part — the moment functional m(lambda) = 1/lambda +
lambda/3 is UNCHANGED, because every extra square class costs O(1)
absolute in certificate units. That is the exact analogue of the J1
finding from this morning, arrived at independently. Symmetry type is
a central-point phenomenon; polylog windows see unitary statistics.

**What does not.** The landing survey recorded, with HIGH confidence,
that our machine sidesteps the quadratic-ALS wall because its prime
side is orthogonality plus congruence counting. **That is refuted.**
Paper 1's ALS-free prime side is an artifact of the FIXED-MODULUS
group structure — characters mod q form a group, orthogonality is
exact — and not a property of the certificate architecture. Real
characters carry chi_d(mn), so the effective modulus is X^2 and Paper
1's decisive X < q/2 corresponds to lambda < 1/2; the certificate
turns positive only at lambda > 3 - sqrt6 = 0.5505. In that gap
ALS-grade input for real characters is required, and Heath-Brown's
epsilon-loss is rigorously fatal at polylog budget (Liu's exp_4(C/eps)
constant). The wall's mechanism, named: Lambda-duals meet 1/L-values
where the moment literature's divisor-duals meet zeta-shifts — which
is why Li 2024 and Shen-Stucky 2024 broke it for Hecke/divisor
coefficients and nobody has for Lambda.

**The cell is empty because the wall is real for everyone, us
included.** Corrected in all three places the hopeful reading was
recorded (NEXT-PAPER.md, the-landing.md, RH-LANDSCAPE entry 1).

**What survives, and it is not nothing:** an assemblable
UNCONDITIONAL fallback — >= 5/12 - eps distinct zeros at
lambda = 1/2 - eps, which would be the first window statement of ANY
kind in the number-field symplectic family; a lambda -> H(lambda)
conversion table that turns partial bilinear progress into partial
theorems; and a coherent GRH-conditional route to the full 2/3. Also
caught: "Jutila's bound" is misattributed throughout our notes — the
statement is Granville-Soundararajan, GAFA 2003, Lemma 4.1.

Process note: this is the protocol working at its best. A claim we
had recorded at HIGH confidence, and had already used to rank our next
project, was destroyed by the one study commissioned to test it — one
night, before any investment. The correction cost hours; believing it
would have cost weeks.

## 2026-08-25 07:38 — Cited in the literature; the main theorem subsumed; the wall vindicated

Hua–Yang posted v2 on 24 Aug 05:49 UTC, 71 minutes after the email
announcing it. Full 35-page read done and appended to
hua-yang-v2-assessment.md. Three things settled today.

**1. The polylog cell is no longer ours alone.** Their v2 range,
(loglog q)^{1+eta}/log q <= T <= (log q)^A, contains ours entirely,
same family, same statistic, constants marginally above our headline
(0.6725 vs 2/3; 0.8363 vs 5/6 — exactly our own MT-variant figures).
Our main theorem is subsumed as a statement. It stands as an
independent second proof, and our priority on the cell is intact and
dated (deposit 17 Aug vs their v2 24 Aug; their v1 contains no polylog
statement, verified in the v1 deep read).

**2. The extension is sound, and nothing traces to us.** Every device
in v2 has a v1 antecedent or is standard technology: Selberg's
family-averaged counting (valid to q^{1/4-eps}) replaces the explicit
|t| <= 1 argument bound; their own graded-shell deletion supplies the
height-unbounded strip cap; a new eta-locked quantitative Gevrey
localization carries the tail. Letter 2's specific content appears
nowhere; ZONE-D-RECON was never shared. The prompt was ours, the
mathematics is theirs. No grievance, and none manufactured.

**3. We are in the paper.** Introduction, p. 2: "After the first
version of the present paper appeared, Fredrik Pruzelius drew our
attention to [17] and communicated a CONTEMPORANEOUS manuscript on the
polylogarithmic-height regime, archived at
https://doi.org/10.5281/zenodo.21980224. That communication prompted
us to re-examine the height dependence of our argument."
Acknowledgements, p. 33: thanks by name. AF is cited with the Lean
repository, per our first letter's suggestion. We are not a numbered
reference, and the text does not say the deposit PROVES the polylog
case.

**The vindication worth recording.** Our two-sided wall was derived
and audited at ramp width w = O(1). Instantiated at THEIR width
w ~ L, our own lower-bound formula predicts their floor to the
exponent: D0 >~ loglog q/log q, exactly where their range stops. The
obstruction theorem does not merely describe our architecture — it
predicts where theirs runs out. And their floor is not optimal within
their own method: Beurling/Ingham windows (our construction, kernel-
stamped this week) would reach TQ ~ loglog q (logloglog q)^2. We hold
a theorem that explains their limit and a tool that would improve it.
The recon's "sliver" claim was a window-class artifact; MAP.md needs
that correction.

Standing after two weeks: the family theorem is no longer a first, but
the method work is ours and unduplicated — the Lean arm (136 theorems),
the two-sided wall as an obstruction theorem now empirically confirmed
by a competitor's floor, Proposition W1, Part II's strip-conditional
route, and the J1 currency finding. Correspondence deferred at
Fredrik's call; he is travelling.

## 2026-08-25 — Referee notes SENT to Hua–Yang

The full-read notes went out in the existing thread: the clean verdict
with its enumerated checks, the Selberg import verified at source, the
Carleman class-swap improvement (their floor to
(loglog q)(logloglog q)^{2+η}/log q, constants unchanged, their own
Lemma 9.1 verbatim), the Poisson–Nevanlinna explanation of why their
floor sits where it does, five editorial items, and one sentence noting
that the deposit contains a proof rather than only a description.

Two reviews fed it: ours (`external-review/hua-yang-v2-referee-notes.md`)
and an OpenAI adversarial pass Fredrik commissioned
(`adversarial_review_hua_yang_v2_2026.pdf`), merged with a critical
filter in `hua-yang-v2-review-merge.md` — one item adopted from theirs
(the Near-Microscopic/mesoscopic terminology split), three rejected with
reasons. Both passes independently found no proof-level defect.

Process lesson, recorded because it cost Fredrik half an hour at an
airport: HTML mail must be sent with real tags, never escaped; threaded
drafts live in the conversation, not the Drafts folder, and that must be
said when handing one over; and imposing a font is decoration, not
formatting — structure only, and let the client choose the typeface.

## 2026-08-25 — Cross-review round on the Carleman note: the critic wins one

Fredrik ran the note through an external OpenAI pass
(external-review/openai-critique-carleman-note.md); a fresh Fable
adjudicator then judged every claim against the sources
(carleman-critique-verdict.md). Outcome: the critique upheld on
essentially every point — including one where it beat our own first
reviewer.

The score that matters: (i) the containment statement added in the
morning's edit round was literally false as written (C(C,R) has no
compact-support requirement; f ≡ 1 is a counterexample) — this was
precisely the un-reviewed fresh material the review prompt was
weighted toward, and the process caught it before sending; (ii) the
note's "imported verbatim" claim was false — HY §3 and §7 each compare
O(1/(TQ)) against the OLD floor as (log Q)^{−1−η}, and §5, §8 and
Prop 2.3 re-fix the Gevrey standing assumption — all now covered by a
new change-list item (f); (iii) on the direct conflict between our
first reviewer and the critique over HY (9.2.8), the ADJUDICATOR RULED
AGAINST OUR REVIEWER: HY indexes shells by absolute ordinate, their
display is exactly correct, and the (T+1)^{24λ} factor is an artefact
of our own shifted shells. The false parenthetical is removed (P5) and
a dated correction appended to VERDICT-CARLEMAN-NOTE.md.

Nine patches applied mechanically from the adjudicator's list; rebuilt
green, 14 pp. The improvement itself survived every round untouched —
the core mechanism has now been through three adversarial passes
(in-house Fable, OpenAI, Fable adjudication) with no mathematical
defect found.

OPEN ITEM, flagged to Fredrik: the referee letter SENT to Hua–Yang
this morning contains the same false (9.2.8) claim as its small item
(3) ("a factor (T+1)^{24λ} is silently absorbed. True, but..."). The
claim is wrong — their bookkeeping needs no such factor. The
forthcoming mail delivering the note should include a one-line
retraction of that item; drafted next.

Process lesson, inscribed: a reviewer saying "confirmed against the
display" is a claim, not evidence. The morning's referee letter went
out with an item resting on exactly such a confirmation. Two
independent readers disagreeing is the only signal that forces the
source back open — which is why the cross-review round exists.

## 2026-08-25 — CARLEMAN-NOTE deposited on Zenodo (its own concept DOI)

Published as a standalone deposition, per the agreed route (a):
version DOI 10.5281/zenodo.22096771 (v1, 25 Aug), concept DOI
10.5281/zenodo.22096770. Publication type Preprint, CC-BY 4.0, ORCID
attached; related works: "Is supplement to" arXiv:2608.16034 and
"References" 10.5281/zenodo.21980224 (the project deposit). The
uploaded PDF is byte-identical to the post-adjudication build
(md5 a80dfb8e30540ed5944c85ffa76c1787). The description carries the
provenance paragraph: originated in referee correspondence, deposited
as a separate citable companion by agreement with the authors, under
their independent check. Chrome flow as usual: Claude filled the
forms, Fredrik clicked Publish. Next: DOI mail to Yang (promised),
and their revision will cite the sharpening.

## 2026-08-26 (23:32) — Night shift: the style campaign's foundation

Sodergren's criticism (chatty, repetitive, uneven) was converted from
feedback into infrastructure and a tested method, in one evening:

1. **The style contract as a loadable skill** —
   .claude/skills/math-prose/SKILL.md: register blocklist, say-it-once
   with cross-references, uniform-level rule, and the math-freeze
   protocol for style passes over verified text. Binding for every
   prose-touching agent.
2. **Mechanical verification** — scripts/prose_lint.py (blocklist,
   repeated n-grams, near-duplicate sentences) and
   scripts/math_freeze_check.py (display/theorem environments
   byte-diffed). The linter's first run on v2.4.1 confirmed the
   criticism empirically: 7 blocklist hits, phrases repeated 3-4x.
3. **The repositioned paper's OUTLINE** (repositioning/OUTLINE.md):
   8 sections, 25 pp budget, thesis "why every theorem in this method
   class looks the way it does"; repo nicknames banned in print; two
   verification gates flagged (the w ~ L wall instantiation and the
   function-field conclusion need hostile passes before print). The
   pruning map classifies all 15 tex sections: 3 survive, 8 collapse
   to citations, 4 die.
4. **PROSE-INVENTORY of v2.4.1** (144 located defect sites): 21
   repetition stories over 51 locations (worst: the G1-G3 closure
   told 8 times), 77 chatty passages (53 version-history
   parentheticals, default deletion), 16 uneven-level passages with
   verdicts. Worst sections: 1, App B, 4, 7.
5. **The sample pass on section 4** (repositioning/sample-s4/):
   all 21 dispositions applied, math-freeze PASS (4 lemma statements
   + 10 displays byte-identical), lint clean, prose -19 percent, no
   fact lost — orphaned facts relocated. Awaiting Fredrik's verdict;
   on approval the same treatment rolls over the full manuscript as
   v2.4.2, guided by the pruning map (the 4 DIES sections deleted
   rather than styled).

Sequence agreed with Fredrik: v2.4.2 (math frozen, prose tightened,
pruned) first — the restructure then starts from clean text.

## 2026-08-28 (00:41) — The 2.4.2 style pass: complete

The full manuscript went through the calibrated protocol in one
evening: seven agents over thirteen extracted units, each under the
skill (all amendments), the inventory's dispositions, a mandatory
deleted-fact ledger, and the per-unit closing audit (freeze + lint +
manual ledger walk). Reassembled, the document passes the GLOBAL
freeze check against the pre-styling state — every display, theorem
statement and constant in the whole manuscript byte-identical — with
zero blocklist hits, a building tectonic run, and a PASSING
consistency checker.

Numbers: 33,844 words (2.4.1) -> 26,051 words (-23.0%), of which the
phase-1 deaths (the obsolete prior-work section, the four-wall map)
account for -10.8% and pure styling for the rest. 4,578 -> 3,727
lines. The abstract now carries the dated Hua-Yang note — the
uninhabited-cell claim is historically framed ("at the first
deposit"), and Section 2 is the dated record of the subsumption, the
citation, and the companion note.

Process notes for the record: (1) the pruning map's DIES
classification was written for the restructured paper, not for
2.4.2 — reference analysis saved sections 7 and 9 (27 inbound
references; the P(lambda) definition consumed by section 10); (2) a
textual cross-reference ("the frontier section below") escaped the
label grep and was caught by a unit agent — textual references are
now a reassembly checklist item; (3) one agent caught an error in
the coordinator's keeper map (the 16pi story attributed to App C);
(4) the front matter, belonging to no unit, was styled last and held
both the final blocklist hit and the stalest claim in the document.

Remaining before deposit: Fredrik's read; the release dance (2.4.2
stamps, build id, presentation pass, snapshot with export-ignore
sweep); STAGING FREEZE; Zenodo publish. The sanctioned-edit
candidates (17 collected across units) are the restructure's opening
worklist.

## 2026-09-04 23:32 — Final audit of 2.4.2, Phases 0–1: mechanical PASS, one new statement defect found and fixed, 2.4.3 baseline

Fredrik asked for a last analysis of 2.4.2 at highest rigour before a
reworked version reaches Södergren, and agreed to the four-phase plan
(0 mechanical/cross-artifact/dated claims; 1 statement hygiene +
dependency graph + the sanctioned statement edits as 2.4.3; 2 blind
hostile Fable read; 3 constants ledger + information preservation).
Decided: Södergren waits for the repositioned paper; 2.4.3 is the
baseline the restructure starts from. Records: `audit-242/`.

**Phase 0** (`PHASE0-mechanical.md`): both documents build with zero
undefined references and zero overfull boxes; checker PASS; lint zero
blocklist hits; `lake build` green (8795 jobs), exactly one intentional
sorry; all seven Lean identifiers cited in the tex exist. Findings: five
textual leftovers of the 2.4.2 deletions that the reassembly missed — the
extended summary still described Hua–Yang's v1 as occupying "the adjacent
cell", "compared in detail after Table 3", "reaches no window with
T → ∞" (false since 24 Aug, and contradicting the abstract's own dated
note); the HY26 bibliography entry carried the v1 title and "See the note
after Table 3"; Section 2 said v2 extended their range "downward" (v1 was
(Q^{−α}, 2Q^{−α}]; the extension containing our window is upward —
verified against both PDFs); "Lemma D remains open" pointed into the
deleted Section 11; "(G3)(c)" pointed at a proof paragraph title that
styling had removed. Cross-artifact: "70 theorems" in three places and
A.5's file list dated from 15 Aug — the project's own Lean files hold 163
theorem declarations (14 files) plus 1063 vendored upstream; ten
bibliography entries were never cited (the comparison table that cited
them died in 2.4.2); the unnumbered main theorem coexisted with an
auto-numbered "Corollary 1.1". Verified at source: Hua–Yang's two
sentences about us (p. 2 and the acknowledgements), their v2 range, AF26's
Theorem A constants, Lemma 2.2, the §7.2 ceiling, the absence of "Remark
7.2". The remaining external citations are with a verify-at-source agent
(`PHASE0-citations.md`, pending).

**Phase 1** (`PHASE1-statements.md`): every statement's hypotheses
compared with what its proof uses. One defect not in the sanctioned
queue: **Lemma 3.4 (tail)** used D₀ ≤ T "here and only here" and then
D₀ = o(T) in the j > T block, with neither in the statement; as stated
the lemma is not what the proof proves. Fixed as N3: hypothesis
1 ≤ D₀ ≤ T/4, condition A6 := D₀ ≤ T/4 (the numerics already had
D₀/T → 9/64), and the j > T block re-proved from exactly that hypothesis
(the old text also needed T ≥ log(qT), which the new proof does not). The
six queued sanctioned edits executed (X < q/2 and q prime into Lemma
4.4; examples, the diagonal explanation and the divisor-count alternative
into a new Remark 4.5; the 𝒯_q parenthetical out of Lemma 4.1; Lemma 4.4's
"standalone/endgame" sentence gone), plus N2 (Theorem 1.1's 14-line status
paragraph out of the statement), N4 (g defined in Lemma 4.3's statement)
and M9 (the theorem numbered; bridge = Corollary 1.2). Mechanical freeze
check 2.4.2 → 2.4.3: exactly two display bytes-level changes (the A6
display, T → T/4; Lemma 4.4's terminal comma → period); everything else
byte-identical. Mirrors in the review package follow; checker PASS with
freshly built PDFs; lint clean. Hand-recomputed in passing: Theorem HLS's
two constants (15.919, 15.659) and Lemma F's 0.478 l.

Process note: the 2.4.2 reassembly checklist had "textual
cross-references" as an item and still let four through — all in the
front matter and in Section 7's closing paragraph, i.e. outside the 13
styled units. Lesson inscribed: the reassembly grep must cover the whole
file for every deleted object's NAME (Table 3, Lemma D, Section 11), not
only \ref keys.

Next: build-id bump and PDFs for 2.4.3; Phase 2 (blind hostile read of
the assembled 2.4.3 by Fable, no ledger access; second Fable adjudicates;
blind re-proof of Lemma 4.4 from its statement); Phase 3.

## 2026-09-04 23:49 — Citations verified at source; AF26 has a version 2 with a family-average remark

The verify-at-source agent returned (audit-242/PHASE0-citations.md,
adjudicated at the end of the file): eight of twelve items VERIFIED
verbatim (CLLR Lemma 9 / Theorem 1 / Lemma 5, Özlük, Rosser–Schoenfeld
Thms 6/12/15, Bombieri 2000, Dickinson/Bauer/Wu, CCLM17 Cor. 14, all
eleven page references into the Anthropic companion volume, the Lean
pin), two DISCREPANCIES confirmed and queued for 2.4.4 — Appendix C
attributes the sharp additive large sieve N − 1 + δ⁻¹ to
Montgomery–Vaughan's Hilbert-inequality paper, but MV's large sieve is
Mathematika 20 (1973) Thm 1 with N + δ⁻¹ and the −1 is Selberg's
(Montgomery, Bull. AMS 1978, Thm 3, quoted); and Remark 1.3 ascribes the
window (log Q)⁶ ≤ T to the whole conductor-averaged class when it is
CIS's alone (Sono's Theorem 1.1 starts at (log Q)², the same exponent as
ours) — and two UNVERIFIABLE (Gallagher's window parameter; the
Iwaniec–Kowalski / MNT I theorem numbers: books; on the
before-submission list).

The larger finding came as a side note: **AF26 has a version 2**
(arXiv, 19 Aug 2026, 31 KB against v1's 24 KB), which the repository
copy predates. Downloaded, archived, diffed statement by statement, read
(audit-242/af26-v2-assessment.md). Numbering and every imported
statement unchanged; the two errata (Prop. 5.2's error term, Prop. 5.5's
L²√X) uncorrected — v2 was submitted two hours before the erratum note
went out. New: an expanded introduction, Appendix B on the discovery,
acknowledgments, and **Remark 7.2 (Dirichlet L-functions, on average)**:
summing over primitive χ mod q ≤ Q with weights (1 − q/Q)², a weighted
large sieve with constant 1.263 × harmonics for X ≤ Q^{2−ε}, bandwidth
raised to 3/2, "with a Gevrey taper in §2.2 in place of the C² ramp (so
that the analogue of Proposition 4.3 holds for T a power of log Q)",
proportions ≥ 0.811 simple-on-line and ≥ 0.905 distinct, unconditionally
— outcomes only, details omitted, not in Lean, "computed by Easley and
Schrittwieser". No citation of the deposit or of Fredrik's 17 Aug letter
(sent 16:14 UTC, v2 submitted 19 Aug 18:17 UTC); the Gevrey taper for
polylog height is the deposit's device. The cell of Theorem 1.1 is
untouched (their family is the conductor-averaged one); the neighbouring
cell's best unconditional figure becomes 0.811 if their omitted details
hold, and the route — a lossy whole-family large-sieve upper bound, which
the certificate tolerates — is not among those the Part II obstruction
analysis examined. Article edits queued for 2.4.4 (bibitem, the Notes'
"no family average in it", Section 2 paragraph, positioning, Section 9
sentence, Lemma 3.4's "(v1 only)" parenthetical); the article's own
Phase-0 verification of "no Remark 7.2 in AF26" was against v1 and is
corrected in PHASE0-mechanical.md. Two decisions for Fredrik in
PLAN-HUMAN: correspondence with Alpöge about the citation, and Part II's
positioning against 0.811 (candidate night task: a hostile check of the
lossy route). The standing proof-level-only rule for AF26's
Props. 5.2/5.5 stands.

Lesson: "verified at source" has a version stamp. The repository's copy
of a primary source must be re-checked against the arXiv listing at
every audit — the check costs one page fetch.

## 2026-09-05 00:26 — Final audit, Phases 2–3 closed: the 2.4.4 baseline; Lean repaired; the involution bound verified; AF26 v2

Six agents returned (audit-242/PHASE2-adjudication.md holds every
verdict and what was executed). **B, the blind re-proof of Lemma 4.4:**
PROVED-AS-STATED under X < q/2, but nine defects in the proof body —
all in cases (i)–(iii), which the hypothesis makes vacuous and which
were partly wrong for general X (a weight missing its 2πbL factor, an
underivable constant log 4 + 4, a chain one logarithm short) — and a
sharper argument: each m has at most one same-sign partner across both
signs, the pairs form an involution, and AM–GM gives the classes
≤ 4πb·L(L+2), uniformly in T, one full power of log q below the
display. **Sent to a separate hostile Fable pass: VERIFIED**, every
step, brute-force to q ≤ 3000 and residue-enumerated to 10⁵, the
hypothesis X < q/2 shown sharp. It is the J1 over-charge Fredrik
parked on 24/8, now with a two-line proof and a constant. **C, the Lean
claims:** the count 163 included ParityDecoupling.lean (Lemma F(ii)),
committed unfinished in the 24 Aug night shift, never imported, and
failing to compile with seven errors; A.5's "Lemma F(i)–(iv)"
over-reached (F(iv) is proved under an explicit Stirling hypothesis);
three footnotes named declarations that do not prove what the footnote
says. **Fixed by repair, not by recounting:** a Fable agent closed the
seven tactic-level breakages with no statement changed and no sorry;
the file is imported, the build is green (8796 jobs), all 163 own-file
declarations are in the import closure, #print axioms clean on every
named declaration, exactly one sorryAx (the intentional specification).
Twenty moderator red flags; four local ones executed, the rest are the
restructure's §8 compression. **E, the constants:** 115 match, 6
mismatch, 12 not recomputable; the one printed inequality false as
stated was 0.02980 τ⁻² (supremum 0.0298048); the A.3 "measured" fit had
been taken on a roundoff-contaminated range. **F, information
preservation:** 117 kept, 2 weakened, 1 lost of 120 ledger entries;
restored. **A, the single hostile full read:** died on the API's
64k-output-token limit before writing a line; relaunched on 2.4.4 as
two section-split readers with incremental writing.

**2.4.4** (content commit follows this entry): Lemma 4.4 proved under
its hypothesis alone — the display ≪ (log qX)³, the vacuous cases gone,
one representative per residue class, the diagonal's residue
enumeration restored, the rate paragraph stating the proof's own bound
and the numerical threshold (q ≥ 10⁷) at which the display holds with
implied constant 1, Remark 4.5(iii) carrying the verified sharpening
without recomputing §1's thresholds; the Appendix C attribution
corrected (Selberg's sharp form; Montgomery–Vaughan's Mathematika 1973
Theorem 1 with N + δ⁻¹); Remark 1.3's window sentence (CIS (log Q)⁶,
Sono (log Q)²); CLLR cited at Lemma 9 and the proof of Theorem 1; the
Lean inventory exact and every Lean footnote pointing at the declaration
that proves it; six constants corrected; the flat-top check, the
quadrature check and the residue enumeration back in; the tables
numbered 1–4; AF26 version 2 recorded (abstract clause, §2 dated
paragraph, §9 sentence, the closing notes, the bibliography, the
repository rename); four moderator sentences cut. Freeze diff vs 2.4.3:
two displays changed (Lemma 4.4's, the 3.1005 constant), one new
display (the Cauchy–Schwarz bound in case (iv)); everything else
byte-identical. Checker PASS, lint clean, both builds clean.

Three lessons inscribed. (1) A 46-page hostile read is two agents or
none: the single reader died at the output limit with nothing written —
split by section, write incrementally. (2) "Theorem declarations in the
project's own files" is not a claim about verification unless every
file is in the build; count what the root imports, and make the README
say which. (3) The repository's copy of a primary source has a version
stamp; check the arXiv listing at every audit (AF26 v2 had been public
for sixteen days).

## 2026-09-05 01:03 — Final audit closed: the two blind hostile readings, 2.4.5

The single hostile reader having died at the output limit, two
section-split Fable readers read the 2.4.4 text blind (A1: §1, §3,
Appendices A and C; A2: §2, §4–§7, Appendix B; both with the AF26 and
Hua–Yang PDFs, nothing else). Result: **no FATAL finding in either
half; one SERIOUS; 29 MINOR; 14 TASTE.** The SERIOUS one is exactly
the kind of thing a first-page reader trips over and an author never
sees: the Gram matrix $G_\chi$, the object every zero-side lemma is
about, was described in a clause ("the Gram matrix of the Weil
Hermitian form against the lattice states") and never displayed; the
transform convention and the support of the window were nowhere
stated; and under the source's convention the printed modulation
$e^{-i\tau_k u}$ places each character's window at $(-2T,-T]$. §1 now
defines all of it by a display. The MINOR findings that mattered: the
"made explicit" error display was false as an inequality (the buffer
$4D_0/T$, of the same order as the $16\pi$ term, and the
$+1/(\log\log q)^2$ of $2/3 - H(\lambda(q))$ were missing); $s_2$ was
defined as "double" where the rank bound and the $5/6$ variant need
"multiplicity at least two"; Lemma 4.3 attributed the whole of
$m(\lambda)$ to the prime diagonal, which gives $\lambda/3$ only, the
$1/\lambda$ being the archimedean square of (R3); Lemma F(iv)'s
"$0.229\,l^2$" is explicit only from $l \gtrsim 2700$ (the Lean's own
threshold is 4000) — downstream uses now read $l^2/4$ from $l \ge 60$;
Lemma 3.3's two "-shape" displays disagreed by a factor $w$ and carried
the wrong derivative order; six "repository draft, Appendix B.x"
citations in proofs pointed outside the article for standard facts;
Lemma 4.2's parity identity had an $O(1/q)$ that is exactly
$-(1\pm1)/(q-1)$; Lemma 4.3's error term forgot its own normalisation;
a composite-$q$ aside was false. One finding refuted: the general-$c$
rank–trace inequality is in the source preprint's Lemma 3.2 as cited
(the reader could not open the preprint). Everything recomputable was
recomputed clean by both readers, including the (G1) transcription
fact against AF v1's proof and the involution bound of Remark 4.5(iii).

**2.4.5** (content commit follows): all confirmed findings executed;
freeze diff against 2.4.4 = five displays (the $G_\chi$ definition,
Lemma 4.3's error terms, the §1 error display, B.6's envelope inputs,
the (G1) constant) and one display re-set on two lines; the statement
changes listed in SANCTIONED-EDITS.md; everything else byte-identical.
Builds clean (no overfull hbox left), checker PASS, lint zero hits.

**The audit is closed.** Four phases, seven agents that returned (one
that did not), three baselines (2.4.3 statement hygiene, 2.4.4 the
batch of Phases 0–3, 2.4.5 the hostile readings), one Lean file
repaired, one primary source found to have a version we had not seen.
Standing for the record: the theorem's proof survived two blind hostile
readings with no FATAL and one SERIOUS-by-omission; what a specialist
will now find is the restructure's material (§8, the repository
pointers that remain as provenance, Theorem S's ledger), not the
mathematics. Open, and Fredrik's: the v2.5 integration of the verified
$4\pi bL(L+2)$ bound (it removes the $16\pi$ term and collapses the
$\varepsilon_0 = 0.5$ threshold), the deposit, the AF26-v2
correspondence, and the repositioned paper for Södergren.

## 2026-09-05 22:44 — A naive ChatGPT read of 2.4.5: no mathematics, one real question

Fredrik handed the 2.4.5 PDF to ChatGPT with no prompt
(external-review/granskning_dirichlet_L_functions_v245.pdf; critique in
external-review/openai-critique-v245.md). Verdict there: MAJOR REVISION,
no fatal gap, reposition against Hua–Yang v2, make (G1)/(G3) and the
λ(q)-uniformity explicit propositions, cut the audit-log register, split
Part II, half a page of provenance. Checked: arXiv has no Hua–Yang v3 —
the "big change" is the v2 of 24 August we recorded on the 25th. The
review is structural (it says it ran no Lean and reproduced no import),
finds none of the audit's sixty items (it read the fixed version), and
misses AF26 v2's Remark 7.2. Every accepted point is already in the
OUTLINE or PLAN; two additions (the c_ϱ double use, the l/ℓ/L
collision) go to the restructure's worklist. The one genuine question:
its target paper (the same theorem as an independent proof, 28–32 pp)
is not the OUTLINE's structural paper. Decision for Fredrik in
PLAN-HUMAN, with Claude's suggestion: (A) first.

## 2026-09-06 01:01 — Version 2.4.6: the presentation edition; the sharpening integrated; a seven-unit prose pass; three hostile referees; the freeze script repaired

**Scope** (Fredrik, 5 Sep evening: "fixa allting annat som kan
fixas och kalla den versionen 2.4.6", no Part I/II split yet; "ja,
jag följer ditt råd" on integrating the verified sharpening; the
abstract's version-and-date language "känns fel"; shorter sentences
and fewer parenthetical layers endorsed after the register
measurement against Hua–Yang and Alpöge–Furman). Baseline 2.4.5
(f706d4f). Full change list and the coordinator's deleted-fact ledger:
audit-242/V246-changes.md.

**Mathematics.** Lemma 4.4 is proved by the hostilely verified
involution argument with the bound 4πbL(L+2), uniformly in T ≥ 1
(PHASE2-involution-verdict.md); condition A8, the explicit error
display, Table 2 (A7 binds at every ε₀; q₀(0.5) 10^3357 → 10^362),
the crossovers and D.7 recomputed with audit-242/scripts. Freeze diff
against 2.4.5 = exactly the sanctioned set (14 blocks out, 17 in).

**Structure.** Table 3 → Proposition 5.1 (uniformity at λ(q), (a)–(h)
with proof); (G1)–(G3) → Propositions 7.1–7.3 with proofs; §7 retitled;
the admissibility audit → Appendix E; new abstract, an Introduction in
place of the extended summary, a slim title-page note, a closing
"Code, data and provenance" note; §8 compressed; the source notes and
the two primary bibliography entries reduced to data; C_2 for the
envelope constant, ℓ written out.

**The prose pass** (seven Opus units A–G under the math-prose skill,
the August protocol and the 2.4.6 rule; ledgers in
audit-242/prose246/NOTES-*.md): whole document 27.7 → 16.8 words per
sentence, em dashes 193 → 7 (all seven inside frozen statements and
tables, queued as sanctioned edits); main text 33.1 → 17.0 with zero
em dashes; longest editable sentence 35–58 words. The agents' own
mechanical checks caught three near-misses before delivery (a dropped
"exactly", a dropped subject, a dropped "no") and flagged one real
defect (Appendix E's justification of "A5 never binds").

**Tooling defect found and fixed.** scripts/math_freeze_check.py used
re.findall with a capturing group, which returns the environment NAME,
so the statement freeze had been vacuous since 24 August: only the
\[...\] displays were ever compared. Demonstrated with a mutated
Lemma 3.2 (old script PASS, corrected script FAIL); corrected to
finditer, with tabular and the appendix statement classes added.
Retroactive check of the 2.4.2 style pass: two frozen blocks changed
then, both vocabulary-only (Theorem 1.1-MT "endgame term", Lean
identifiers in a table). All 2.4.6 units re-verified under the
corrected script.

**The referee round** (three Fable readers on the assembled text, each
with a word-level diff against 2.4.5 and the style contract;
audit-242/prose246/REFEREE-R1/R2/R3.md, REFEREE-ADJUDICATION.md):
FATAL 0, SERIOUS 16, MINOR 83, TASTE 71. Role-1 verdict from all
three: the prose pass changed no mathematics. The SERIOUS items were
descriptions of Lemma 4.4 left true-of-2.4.5 by the sharpening (the
Lean claims in the abstract and two footnotes, "case (iv)" in B.3,
"A7 binds at ε₀ ≥ 1", the T-hypothesis in Appendix E), defects in the
text written yesterday for 2.4.6 (Proposition 5.1(b), (d) and its
conclusion; Proposition 7.1's statement carrying commentary and a
proof deferred to the repository while B.6 pointed back at it; "the
table" in Corollary 1.2's proof), five unledgered deletions (all
restored: the Bauer/Wu height requirements and the disjointness line,
"checked numerically to q = 10^6", the two source-notes facts, the
deposit date), and three pre-existing referee-level exposures
(Appendix E's completeness claim, now "extends ... provided T enters
only through the three gates"; the repository-proved statements of
§9–10, wording downgraded). The one change to a 2.4.5-audited
display: R2 S5-2 — the §1 error display's remainder
O((log q)^{−1−ε₀}) omitted the 1/L taper terms (a, b = 1 − O(1/L),
m(λ₁) − m(λ)) that §5's rate paragraph already listed; the remainder
is now O(1/log q), Proposition 5.1 carries item (h), and the
conclusion reads O((log q)^{−ε₀}) + O(1/log q). Theorem 1.1 and every
threshold unaffected. Executed: all SERIOUS, 78/83 MINOR, ~50/71
TASTE (96 coordinator replacements + 67 by three Opus agents, each
unit freeze PASS); the rest queued in repositioning/SANCTIONED-EDITS.md
and PLAN.md (bibliography pass; journal-level exposures).

**Verification of the release state.** Freeze PASS against every
intermediate state; diff vs 2.4.5 = the sanctioned set plus the four
referee-round blocks (the §1 display, Propositions 5.1 and 7.1, the
Table 3 row label); checker PASS; lint zero blocklist hits; tectonic
builds both documents, 46 + 21 pages, no overfull hboxes, no
undefined references. Release dance follows this entry: content
commit (= build id), bump commit filling @@BUILD@@ in both tex files
and the Zenodo draft, PDFs.

**Process notes.** (1) A mechanical guard that has never failed is
suspect; the freeze script's PASS was structural. Test guards with a
mutant. (2) A pass that writes new text (Propositions 5.1 and 7.1
yesterday) needs its own hostile read; the referees' SERIOUS findings
concentrated there and in descriptions the sharpening had left stale,
not in the styled prose. (3) Information preservation held: every
unledgered deletion the referees found was restored, and the
reviewer-vs-reviewer packaging conflicts (acyclicity told three times;
Section 8's process content) were resolved to one home each.

**For Fredrik** (PLAN-HUMAN): a 2.4.6 deposit (the draft description is
ready; the public 2.4.1 record still carries the old thresholds, the
70-lemma count and the stale Hua–Yang parenthetical); the display
remainder change above is the one mathematical wording change to know
about; the AF26 v2 correspondence and the (A)/(B) target decision are
unchanged.

## 2026-09-06 22:53 — Version 2.4.7: the second external review applied; the 5/6 argument repaired; the buffer charge corrected to 6D₀/T; Theorem S's 11/12 clause as a liminf

**The review** (external-review/referee_review_v246_english.pdf, a
ChatGPT read of the 2.4.6 PDF from the memo
openai-review-prompt-v246.md): FATAL 1, SERIOUS 3, MINOR 8, and a
positive overall verdict (Lemma 4.4 sound, Propositions 5.1 and
7.1–7.3 an improvement, the Hua–Yang positioning proportionate,
"independent proof" the right phrase, Part II not harming Part I once
its labelling is tightened). House protocol applied; the assessment
is external-review/openai-critique-v246.md.

- The FATAL item is refuted: the conjugation identity is printed as
  $\overline{L(\bar s,\chi)} = L(s,\bar\chi)$ with the bar over the
  whole left side, correct for every character; the reviewer's
  PDF-to-text extraction dropped the overline (Fable-confirmed, with
  the pdftotext reproduction).
- The one real proof-level defect: Section 5 justified the 5/6
  distinct-zero bound with the per-site heuristic "1 ≥ (3m − m²)/2",
  which does not apply to the truncated compression, while Lemma
  3.2's proof already derives s₁+s₂+p ≥ ½(4 tr Â − N(I′) − ‖Â‖²) and
  says "used in Section 5" — Section 5 did not use it. Rewritten to
  average that variant with the same inputs as the s₁ chain;
  H_dist(λ) := (3 − m(λ))/2 defined; N_{d,χ}, avg_χ and avg N defined
  in Section 1. Hostile Fable verification: CORRECT (the variant is
  proved where claimed and does not depend on truncation fractions;
  the expansions 5/6 − H_dist = (1/3)/log log q + … check).
- Theorem S: "under ZFS(2−ε, δ, B) for each ε: at least 11/12 − o(1)"
  was false for fixed ε (H₂(2−ε) = 11/12 − ε/12 + O(ε²)); now a liminf
  under the hypothesis for every fixed ε (sanctioned statement edit;
  Fable: correct, no new claim).
- The uniform-in-T paragraph is labelled an observation; "quasi-RH-
  hard" scoped to the route analysed; Section 9's saturated input
  stated as a hypothesis; "sharpest available" and "tends to Part I"
  reworded; "least prime" → "a threshold".

**The buffer charge, found as an aside.** The Fable verifier of the
5/6 repair read the chain end to end and found that the explicit
error budget of Section 1 charged the buffer 4D₀/T while the
theorem's own quantity costs 6D₀/T: Lemma 3.2's s₁ counts the
buffered window I′, Theorem 1.1's N^s_0 counts (T,2T], and the
return costs avg N(I′∖I) = (2D₀/T)(1+O(1/l)) avg N beyond the 4D₀/T
of the term 2N(I′). Section 5 had identified the return with A8's
4D₀/T and Appendix E had identified the same 4D₀/T with 2N(I′). The
2.4.5 display, audited in Phase 3 and by two hostile readers,
therefore bounded avg s₁/avg N (the I′-count), not the theorem's
proportion. Corrected: the display bounds avg N^s_0(T,2T)/avg N with
6D₀/T = (27/32)(1+ε₀/4)²(1+o(1))(log q)^{−ε₀}; A8 carries 6D₀/T (its
roots 10^16.33, 10^7.65, 10^4.69; A8 still binds nowhere, Table 2
unchanged); the off-diagonal-versus-buffer crossovers 10^29.43,
10^22.76, 10^13.98; the buffer below (2/3)/log log q throughout (its
ratio peaks at 0.79 near 10^7.25 for ε₀ = 0.5); at ε₀ = 0 the budget
is vacuous (2 − 27/32 − 4/3 < 0; vacuity from D₀/T ≥ 1/9). D.7's
roots updated; audit-242/scripts/a8_buffer_247.py reproduces every
figure. A second hostile Fable verification: CORRECT on the
accounting (the −2N(I′) term is a floor of the method; the trace
counts I), every number reproduced independently to 30 digits, no
stale sentence left, the Section 5 chain correct. Its optional
sharpening (absorb the return through tr P₁ ≤ s₁(I) + ε_B, recovering
4D₀/T by a mechanism the text does not contain) is queued in
SANCTIONED-EDITS as a mathematics change.

**Verification of the release state.** Freeze diff against 2.4.6 =
Theorem S, the Section 1 display, Proposition 5.1 and Table 1 (all
intended, listed in audit-242/V246-changes.md "Version 2.4.7");
checker PASS; lint zero blocklist hits; both documents build (46 + 21
pages). Version stamps 2.4.7-draft; the release dance follows this
entry (content commit = build id, bump, PDFs). The Zenodo draft is
audit-242/zenodo-description-247.md.

**Process notes.** (1) A pointer that says "used in Section 5" must
be checked at its use; the four-phase audit and three referee
readings verified Lemma 3.2's proof and Section 5's chain separately
and never asked whether the second used the first. (2) Window
bookkeeping (I′ against (T,2T]) is invisible to per-lemma audits;
only a reader who follows one quantity from the lemma to the theorem
sees it. Both display changes of this night — the O(1/log q)
remainder and the 6D₀/T buffer — are of that kind, both are
weakenings, and neither touches Theorem 1.1. (3) The explicit error
budget of Section 1 is the least-protected part of the paper: it sits
outside every statement environment, so the freeze never guarded it
and no lemma's audit covered it. It now has its own script.

**For Fredrik.** The deposit decision now concerns 2.4.7 (PLAN-HUMAN);
the two display changes are the things to know; nothing else in the
theorem, the thresholds or the positioning moved.

## 2026-09-06 23:54 — Version 2.4.8: four end-to-end chain audits and a cold referee read of 2.4.7; the congruence term's scale corrected; the Hua–Yang positioning corrected with attribution

**Mode.** Every real defect of 2.4.6–2.4.7 had sat in the seam
between a lemma and the theorem. So four hostile Fable readers each
followed ONE quantity end to end, rewriting the chain as a derivation
with every constant (audit-247/CHAIN-A: avg N^s_0; CHAIN-B: avg N_d;
CHAIN-C: the second moment and the remainder, with a three-scale
ledger and a 15-row error table; CHAIN-D: A1–A8, Table 2, the T-gates),
and a fifth read the PDF cold as a journal referee with no repository
access (COLD-READ). Totals: FATAL 0; SERIOUS 2 (one defect, found
twice); MINOR 19; TASTE 20; cold read A 0, B 6, C 17, D 8, "Part I
proved on the page". Fredrik also ran a second ChatGPT review of
2.4.7 without the memo (external-review/family-theorem-v247-referee-
review.pdf; critique openai-critique-v247.md): no mathematical
finding; it named Sections 6–7's normalisations as the one remaining
risk, which is where the chain audits found the defect.

**The scale of the congruence term** (Chains A and C, independently;
verified by me against Section 6, Proposition 7.2, B.6/B.7 and Lemma
4.3, and by the batch verifier at source). Lemma 4.4's 4πbL(L+2) is a
bound on the reduced second moment M̄ (the source's (5.10) scale, main
term (b/2π)LTl²); the certificate's ‖Ĝ‖²_F is M̄/(a²L²). Since 2.4.5
the text divided the bound by avg N ≍ Tl/2π directly and printed the
rate 8π²λ(λl+2)/T ≍ (log q)^{−1−ε₀}; the correct rate is
8π²(λl+2)/(a²λl²T) ≍ (log q)^{−3−ε₀}, a factor a²L² (≈ 7·10³ at log q
= 100) smaller. Safe direction: Theorem 1.1, the display and A8 were
valid upper bounds; but "the same order as the trace error", all five
crossover moduli and the A8 roots described a phantom, and the
16π(log q)^{−ε₀} term that set q₀(0.5) = 10^3357 through A8 in the
versions through 2.4.5 carried the same mis-scaling. Executed: the
display of Section 1 has the buffer 6D₀/T as its only explicit error
term and names the congruence term inside O(1/log q); the crossover
sentences are gone (the term is below both comparators for every q ≥
10⁴, maximal ratios 0.28 and 0.20); A8 carries the corrected term with
a = 1 − 2/L, nominal roots 10^7.84, 10^5.32, 10^4.40 (10^8.37,
10^7.35, 10^8.35 with the prime part as Lemma 4.1 gives it), labelled
a necessary condition; Table 2 unchanged.

**The positioning against Hua–Yang** (COLD-READ F35; verified by me
against their v2 PDF, §7.2, p. 20–21). Their Section 7 evaluates the
family second moment by exact character orthogonality below the
modulus and bounds the class nm ≡ 1 (mod q) by "inversion modulo q,
restricted to [2, X], is a partial permutation; therefore
Cauchy–Schwarz gives (7.10) Σ a_n a_m ≤ Σ a_n² ≪ L²" — the involution
argument of our Lemma 4.4, released 24 August. Selberg's argument
estimate and the Hiary–Zhao zero density are their counting
denominator and good–bad decomposition. Our text since 2.4.x said
their prime side "proceeds by different means … in place of the
congruence counting": wrong. Our own hua-yang-assessment.md of 25
August had recorded their (7.9)–(7.10); the article compressed it
wrongly and nobody re-checked their Section 7 — six readers, two
ChatGPT reviews and I took the sentence on trust. And the involution
bound that a blind re-derivation "found" on 5 September (2.4.4 remark,
2.4.6 proof) is their (7.10). Executed: abstract ("by the same
architecture with a zero-density input; developed independently and
deposited before that extension"), Introduction (their architecture,
their (7.9)–(7.10) named as Lemma 4.4's argument, what Selberg and
Hiary–Zhao do for them), Section 2's note, Remark 4.5(iii) (dated
attribution), the proof's paragraph label; correction notes appended
to the two memos, the 2.4.6 critique and the assessment file.

**The rest of 2.4.8** (audit-242/V246-changes.md, "Version 2.4.8"):
B.6's envelope is the source's four-fold minimum with C₂ := c_ϱ =
4‖ϱ_B′‖_∞ + 4‖ϱ_B″‖₁ ≤ 31.3 (the 2.4.6 note "C₂ := ‖(φ²)″‖₁" was
wrong; that norm is 13.2), mass ≤ 4 + 2 log(C₂L/4w); Lemma 3.2's
statement carries the distinct-zero inequality (mirrored, both
files); Lemma 4.3's statement drops "with density l"; J_T defined and
listed as the third taper term; Section 1's list of what O(1/log q)
carries made exhaustive, with the taper terms' signs; the distinct
clause's display (buffer 3D₀/T) and 5/6 − H_dist = ½(2/3 − H); the
height convention and N_d(I′) = s₁ + s₂ + 2p; A6's lower half; A7's
consumer; the tail passage in T-gate (b) and the completeness of the
gate list asserted; the source-numbering convention stated at the
first import; nominal thresholds stated as such; the AF26 errata
named as the reason two statements are consumed at proof level; the
"checked to q = 10^6" fact moved to Section 8; Section 9's "0.14".
Hostile Fable verification of the batch (audit-247/VERIFY-248.md):
scale CORRECT, Lemma 3.2 CORRECT, smaller items CORRECT; it caught
five prose defects (the sign of J_T's effect, a double count of Ψ₀,
the C₂ definition, a one-sided tail bound, a stale sentence, Section
6's "density l"), all fixed; its A8 roots with Lemma 4.1's prime part
reproduced by me.

**Verification of the release state.** Freeze diff vs 2.4.7 = the
seven intended blocks (Lemma 4.4's rate display, the envelope, the
Section 1 display, Lemmas 3.2 and 4.3, Proposition 5.1, Table 1);
checker PASS (rule 1e on the new lemRT); lint zero; builds 47 + 21
pages. Release dance follows: content commit = build id, bump, PDFs.

**Process notes.** (1) "Verify at source" was applied to Hua–Yang's
abstract, not to the section of their paper that does the thing. New
rule: every sentence about a competitor's method is checked against
the section that performs it, and any argument that enters this paper
after a competitor's release is grepped in their paper first. (2) A
blind re-derivation can reproduce a public argument; independence is
not novelty. (3) The chain mode found what six readings missed; it is
now the standard mode for the seam. (4) The stopping criterion (two
consecutive independent full readings with nothing above MINOR) is
still not met: this round found one SERIOUS mathematics-adjacent item
and one positioning error. One more chain-mode round on 2.4.8 with
fresh readers, and Lean for the involution and the distinct variant,
before the repositioned paper.

**For Fredrik** (PLAN-HUMAN): the theorem hierarchy for the
repositioned paper (Montgomery–Taylor as Theorem 1.2 or as the main
theorem); the 2.4.8 deposit; whether to write to Hua and Yang about
the attribution (draft only, your call).

## 2026-11-15 12:56 — Resumption after ten weeks: literature sweep; Johns's 0.9322 rebuilt and audited; Hua–Yang's companion found; Part II overtaken

**State found.** Repository clean at 2.4.8 (6 September); nothing since.
Public record still 2.4.1-draft (126 views, 101 downloads). No
endorsement, no reply in any expert thread since 28 August. Fredrik
asked for status, new papers and a comparison with his TwinPrime
project, then said go on the proposal below.

**The sweep** (literature-sweep-2026-11.md; eleven items with their
verification status). Two bear on the project.

**1. Johns, 30 September** (doi:10.5281/zenodo.23070759; github
nic410/dirichlet-critical-zeros; AI-produced, no human line-by-line
check; cites our 2.4.1 deposit in its Table 1 and §1.5). Claim: for the
primitive characters of conductor q in [ηQ, Q] with weights
w(q/Q)q/φ(q), w(u) = u⁻² on [η, 1], at least 0.9322 − ε of the zeros in
(T, 2T], T between powers of log Q, are simple and on the line,
unconditionally, as η → 0; above 0.6725 at every polynomial height;
0.72–0.74 for flat and dyadic weights. Treated the TwinPrime way
(johns-assessment/): fresh clone at 42c1fda; Mathlib at the pin our
ZetaGap shares, zeta23 from source; `lake build` 9001 jobs, exit 0,
12.5 minutes; our own audit file: both headlines have exactly the pinned
statement types, no hypotheses, axioms propext, Classical.choice,
Quot.sound; the statement pin reproduced byte for byte; 17 non-vacuity
theorems recompiled; the standalone kernel checker over all 185 built
modules, exit 0 (22 minutes; a check the source does not report); the
statement read against the printed Theorem 1.1 row by row, no degenerate
reading; all eleven published constants reproduced by an independent
exact rational evaluation (pc_check.py; the flat profile at support 2
gives exactly our H₂(2) = 11/12). Verdict: Theorems 1.1 and 1.4(a) are
theorems relative to the kernel and the pinned libraries, on our reading
of the correspondence. Not checked: everything Lean does not cover
(Theorems 1.2, 1.3, 1.4(b),(c), Corollary 1.5, the interval certificates
behind 0.9241). Minor findings for the author: `audit.sh` prints
"native_decide: none" on macOS although its `grep -P` does not run; two
source files are imported by no root.

*The mechanism, against our Section 9.* Same certificate; the plateau
F ≤ min(α, 1) on (1, 2) that we could only get from P(λ) under a
zero-free strip is obtained as an upper bound by flattening (Λ − Λ_R,
invisible to primitive characters of conductor ≥ ηQ at height ≤ 3T, with
mean square min(α, 1) log Q), time localisation, and a large sieve whose
constant tends to 1 for weights spread evenly over the scales of q. The
flattening step is the device our obstruction analysis did not consider.
The analysis is not contradicted (2.4.8 confines it to the route
examined); its message is superseded for the conductor-averaged family.

**2. Hua–Yang's companion, arXiv:2609.27808v1**
(hua-yang-companion-assessment.md). C_MT at every T = (log q)^A, A > 1,
fixed prime modulus; arXiv stamp 18 August 05:51 UTC under a September
identifier; the text cites their own paper as version 1 and knows
nothing of 24 August. So a proof of the polylogarithmic-height theorem on
their side is dated sixteen hours after our first deposit (17 August
13:50 UTC) and a day before our letter. The 25 August entry of this log
("our priority on the cell is intact and dated, deposit 17 Aug vs their
v2 24 Aug") stays true with a margin of hours, not a week; independence
holds in both directions. The positioning sentences of 2.4.8 are true and
incomplete; edits queued, nothing executed. Their floor A > 1 also
contains our unpublished height-axis results as statements.

**Consequences** (johns-assessment/README.md §5). PLAN.md's Part II
target is reached and exceeded by someone else, in a weighted variant of
the family; Theorem S survives only as a conditional statement without a
purpose. Part I is untouched by Johns and contained in Hua–Yang twice
over. The AF26-v2 items of PLAN-HUMAN are moot. What remains ours: an
independent proof of the fixed-modulus theorem with explicit thresholds,
the dated deposit that both later works cite, the Carleman note, the
audit trail.

**Also noted, secondary sources only.** OpenAI's release of 6 October
claims a zero-free half-plane Re s > 7/8 (and 11/12) for ζ and Dirichlet
L-functions; if it holds uniformly, ZFS(λ, δ, B) holds for λ ≤ 8/7 and
Theorem S gives 143/192 = 0.7448 without hypothesis, in the range of
Johns's natural-weight constants. Not verified at source; not a reason to
revive Part II.

**Against TwinPrime** (said to Fredrik in chat, recorded here for the
next session). No mathematical link. The structural parallel: both
certificates are ratios of quadratic forms and in both the limit is set
by the distribution input, not the optimisation. The practical
difference: TwinPrime hands a reader a number that can be checked in a
minute, and got replies within hours; this project asks an unknown
reader to trust forty-seven pages, and got silence. Today's Johns check
is the first piece of this repository done in the other mode.

**Process notes.** (1) A competitor's bibliography is a literature
search someone else already paid for: the companion and five other items
came from Johns's refs.bib, not from our own queries. (2) arXiv
identifiers date the announcement, stamps date the submission; a
"since" in a positioning sentence must be checked against both. (3) The
first build command for the kernel checker passed `--help`, which the
tool took as a module prefix and ran over everything at 13 GB; killed
within two minutes, no harm, but TwinPrime's exact runs were live on the
same machine. Read the usage from the binary before running it.
(4) Not done and said so: the hostile read of Johns's §6.2 planned this
morning; the kernel check made it unnecessary for the headline and it is
left as option (c).

**For Fredrik** (PLAN-HUMAN, three new items of 15/11): what this
project is now (close out with a final 2.5 / the short repositioned
paper / verification mode); whether to write to Johns with the rebuild
report; the wording of the Hua–Yang positioning with both dates.
Nothing is committed; the working tree holds PLAN, PLAN-HUMAN, this
entry, three new documents, johns-assessment/ and two third-party PDFs.

## 2026-11-15 18:24 — arXiv is the goal again; the 2.5 batch written and verified twice; two errors of mine and one of 2.4.8 caught

**Decisions (Fredrik, afternoon).** The order: Version 2.5, then the
letter to Johns, then the commit. arXiv is the end goal and a Zenodo
deposit of 2.5 an intermediate step; the close-out I suggested at
noon is off. Recorded in PLAN-HUMAN; PLAN has section A++++++ for the
road from 2.5 to the arXiv edition.

**Endorsement, the record corrected.** I proposed Hua and Yang as the
natural endorsers without reading the outcome of our ask of 25 August:
both had checked and neither qualified (letters/hua-yang-route-reply.md).
Fredrik caught it. The reason was the age of their arXiv records.
Unverified: whether our submission 7970779 and code IMYC8R are alive.
Södergren has seen nothing after 2.4.1.

**Johns cites us, checked again at source.** Table 1 (his §1.2) and the
method section (§1.5, "see also"); the bibliography entry names
2.4.1-draft with both DOIs. The Carleman note is in his literature log
and is not cited. His paper "welcomes independent verification and
corrections" (AI-use statement); my noon wording "asks for" was too
strong and is corrected in PLAN-HUMAN.

**The 2.5 batch** (audit-25/CHANGES-25.md; uncommitted). Abstract,
Introduction, a note of 15 November in Section 2, a paragraph of the
same date in Section 9, a clause at the end of Section 7, the
provenance note, two bibliography entries, stamps, a scope note in the
review package. No statement, constant or proof of Part I is touched;
one new display (Johns's extremal problem, in Section 9). One sentence
with mathematics deleted ("at the price of the constant"), with a
ledger entry.

**Verification** (audit-25/VERIFY-25.md; Fable, hostile, two passes
against the papers themselves). First pass: SERIOUS 2, MINOR 8.
(S1) I had written that Johns proves a large sieve inequality for the
family with constant tending to 1. He says the opposite in so many
words: Theorem 1.1 does not go through LS(C) with C → 1; the constant
tending to 1 belongs to a positive Toeplitz form that dominates the
family form on Q-rough vectors only, and for the family form itself he
has 1.2688 (his Theorem 1.2, 0.8859). The same error stood in
johns-assessment/README.md §4 and in what I told Fredrik at noon;
corrected with a dated note. (S2) The dates I gave set our deposit
against 18 and 24 August and left out that Hua–Yang's version 1
appeared eleven hours before it, with the architecture and
(7.9)–(7.10) at shrinking height. The text now names version 1 and
claims priority only for the proof at polylogarithmic height. Second
pass: SERIOUS 1, a sentence inherited from 2.4.8 that credited the
floor of their version 2 to Selberg and Hiary–Zhao; both are already
in version 1, and the floor is lowered by the Gevrey decay (their
§12). I confirmed each of the three in the sources before changing the
text. Also corrected: Johns's constant for the weight 1 on [η,1] is
0.7382 (0.738253), which I had rounded up to 0.7383.

**Gates after the second pass.** Freeze against 2.4.8 PASS (114 blocks
unchanged, one added); lint output identical to 2.4.8's; checker PASS,
0 failures, 41 warnings; both documents build, 49 and 21 pages.

**Part I can be lifted out.** The proof of Theorem 1.1 uses nothing
from Sections 9–10; the cut touches eleven places
(repositioning/PART-I-CUT.md). The arXiv edition still needs the
decisions of 5/9 and 7/9 and the chain-mode round of the 2.4.8 entry.

**Process notes.** (1) Three of today's errors have one shape: a
sentence about someone else's method written from their summary or
from my own earlier summary (S1 from my assessment's lead sentence, R1
from 2.4.8's text, the endorsement proposal from memory). The rule of
7 September already says to check the section that does the work; it
was applied by the verifier and not by me while drafting. (2) The
verifier's first pass itself passed the clause that its second pass
withdrew, because it had read an introduction and not §12. Two passes
were needed and the second was not redundant. (3) Unrelated to the
mathematics: links in this terminal stopped being clickable; the
session runs the fullscreen renderer inside the IntelliJ terminal,
which captures mouse clicks. Cause of the change not established.

**For Fredrik** (PLAN-HUMAN, 15/11 evening): read the batch, then say
"commit"; three sentences in it are his to accept or reword. Nothing
is committed.

## 2026-11-15 22:36 — Reviewer memo for an external AI review of the 2.5 draft

Fredrik, late evening: earlier editions were given to ChatGPT for
review. Taken as the next step for 2.5, placed before the content
commit (a fix after the build id is set costs a second release dance).
PLAN A++++++ has the box.

- `external-review/openai-review-prompt-v25.md`: self-contained (the
  2.4.6 memo's Hua–Yang section was wrong and the 2.4.7 memo points to
  it). It says what changed since 2.4.7, the last version an external
  reviewer saw, and asks for one reading mode: every sentence about
  another paper checked against the attached PDF of that paper, in six
  groups (the two versions of arXiv:2608.16034; arXiv:2609.27808; the
  dates; Johns; the new display of Section 9; the removed sentence).
  Three positioning questions: would Hua and Yang accept each sentence
  about them; would Johns; what a specialist would accept as the
  contribution of Part I alone on arXiv.
- The memo does not say where our own verification found its three
  errors, only that it found three of this kind: a reviewer told where
  the corrections are reads them as settled.
- Review bundle for upload, outside the repository:
  `~/Downloads/zeta-2.5-review/` (the 49-page draft PDF built 18:23
  with the `@@BUILD@@` stamp, the memo, the four source PDFs; the
  versions of the three arXiv PDFs confirmed from their first pages).
  The tracked PDFs in latex/ are still those of 2.4.8.

Nothing is committed.

## 2026-11-15 23:07 — A lay explainer for a private reader, outside the repository

At Fredrik's request while the external review runs: a six-page
illustrated explainer in Swedish (the problem, a timeline 10 August to
15 November, where the project stands, four ways forward, and the
TwinPrime project with its relation to this one). It is a private
document and is not part of the repository or of any deposit. Dates
and figures were
taken from this log and from TwinPrime's DAGBOK.md; nothing in it is a
new claim. No repository file changed besides this entry.

## 2026-11-15 23:41 — The external review of the 2.5 draft: one false attribution, introduced by the fix nobody re-read; seven corrections; a date in Remark 4.5(iii)

Fredrik ran the ChatGPT review with the memo and the four source PDFs;
the report (six pages) is archived as
external-review/family-theorem-v25-referee-review.pdf and assessed in
external-review/openai-critique-v25.md.

**The finding.** FATAL 1, nothing else, about forty attributions
confirmed with page references. The Introduction said that both
versions of arXiv:2608.16034 add Selberg's argument estimate. Version
1 uses Hiary–Zhao's explicit estimate for |t| ≤ 1 and says Selberg's
"is not needed here"; version 2 uses Selberg's for |t| ≤ q^{1/4−ε}.
Verified by me at (3.3) of both versions before any edit. The sentence
was the replacement text of the second verification pass (R1), the one
I recorded as "not read a third time". This log had the fact on
25 August.

**Edits, first round (three).** The attribution by version, with the
local–remote decomposition named for the upper range; independence
attached to the first deposit in the Introduction and the abstract
(the reviewer's suggestion; narrower, and what the record supports);
"at least 0.9322 (his Proposition 7.3)". One suggestion not adopted
(f ∈ L² in the admissible class: the text gives Johns's (1.3) as
printed).

**Edits, second round (four).** This time the edits were read by a
hostile Fable reader before being called done. It corrected them in
four places: my "at shrinking height" governed the version-2 half of
the sentence wrongly (version 2 needs Selberg's range because its
heights grow); "decay of the window" is decay of its transform;
Johns's Proposition 7.3 certifies with one explicit step function and
does not optimize; and, outside the passages, Remark 4.5(iii) said
that (7.9)–(7.10) of Hua–Yang was released on 24 August, where version
1 has it on 17 August. That last one is inherited from 2.4.8 and is
the only change of 2.5 inside Part I (a date in a remark). Each of the
four checked by me at the cited source lines before it was applied.

**Gates** after both rounds: freeze PASS against 2.4.8 (114 blocks
unchanged, one added), lint identical, checker PASS (0 failures, 41
warnings), tectonic 49 pages.

**Verified on the way.** The first deposit's Zenodo record (21980225)
was created 2026-08-17T13:53:11 UTC (API), ten hours and fifty-two
minutes after arXiv:2608.16034v1 at 03:01:23 UTC. The "~15:30 UTC" of
hua-yang-assessment.md is local time.

**For the arXiv edition** the review's answer to the third positioning
question is recorded in the critique: Part I alone is acceptable as a
contemporaneously developed treatment if the contributions are named
concretely (uniform transfers, Gevrey estimates, error accounting,
delimited formal verification), containment in both Hua–Yang papers
is said early, and the Part II promises leave the abstract and the
Introduction.

**Process.** Three verification passes each found an error in the
previous pass's own fix or in text nobody had re-read (R1 in the
second; Selberg in the third; the scope phrase in my correction of
Selberg). The rule that follows: a fix is text like any other and is
read against the source by someone who did not write it, including
when the fix is the verifier's wording. Not verified tonight:
Selberg's Theorem 8 and Hiary–Zhao's Theorem 1 at their own sources.

Nothing is committed. The draft PDF for reading is the scratchpad
build of 23:40; the tracked PDFs are those of 2.4.8.

## 2026-11-15 23:42 — Decided: 2.5 goes out undivided; a second, short external round on the changed sentences

Fredrik: 2.5 as proposed (both parts in the Zenodo edition; the split
is the arXiv edition), and a last look by ChatGPT at the document as
it now stands. Memo: external-review/openai-review-prompt-v25-round2.md,
five sentences carrying the seven corrections, each to be read against
the source as new text, plus one sweep question (any other sentence
that dates (7.9)–(7.10), Selberg's estimate or the Gevrey taper to the
wrong version). Upload folder: ~/Downloads/zeta-2.5-review/ (the
corrected draft is family-theorem-v2.5-draft-after-review.pdf).
Nothing is committed; the release dance follows the round-2 report and
Fredrik's "commit".

## 2026-11-16 00:08 — Deposit decided; a last reading with four more corrections; snapshot hygiene

Fredrik: publish 2.5 on Zenodo now, later versions can follow; push to
the private GitHub remote once the commits exist. He had asked ChatGPT
whether the document is fit for arXiv (many suggestions, for the arXiv
edition; report not yet in the repository), so the round-2 memo was
not run.

**Last reading.** In its place a second hostile Fable reader: the five
changed sentences SUPPORTED with source lines; a sweep of the whole
text found one SERIOUS and four MINOR items in the same chain of dates
and attributions, four applied (addendum 2 of
external-review/openai-critique-v25.md). The serious one sat in the
note of 25 August: "The independent proof … given here was deposited
on 17 August", which in the present tense is no longer true of a proof
that has used Hua–Yang's (7.9)–(7.10) since 5 September. Version stamp
set to 16 November 2026. Gates: freeze PASS, lint identical to
2.4.8's, checker PASS, 49 and 21 pages, no overfull box.

**Third-party PDFs.** Three tracked files were not on the exclusion
list: Alpöge–Furman v2, Hua–Yang v2, and latex/2608.13637v1.pdf, a
duplicate of Alpöge–Furman v1 that was inside the 2.4.1 snapshot by
oversight. Listed in .gitattributes and the manifest with the two
files of 15 November.

**The redaction rule of 23 August, applied before the snapshot.** An
Opus reader swept the repository for verbatim quotations from private
mail and for deliberation about correspondence. It found three
verbatim quotations that the sweep of 23 August had missed (one in
PLAN, the same one twice in this log) and some forty passages of
deliberation, most of them in letters/ and PLAN-HUMAN.md, several
written after the rule was adopted, two by me on 15 November. Done
tonight: the quotations removed; the passages in this log, in PLAN and
in the two Hua–Yang assessments replaced by the facts (what was sent,
when); a section of hua-yang-v2-assessment.md about the authors as
persons removed; private e-mail addresses and a private name removed
from this log and PLAN. Not done tonight: letters/ and PLAN-HUMAN.md
are excluded from snapshots as a whole until they have been redacted
with Fredrik (PLAN, A++++++), with two review files about the
Hua–Yang paper. Older files that the earlier snapshots already carry
are listed in the same box. The earlier text remains in the history of
the private repository. The 2.5 snapshot therefore has no letters/
directory; the 2.4.1 snapshot had six letter files.

Next: content commit (the build id), bump, PDFs, snapshot, STAGING
FREEZE, the form in Chrome.

## 2026-11-16 00:13 — 2.5 release built; STAGING FROZEN; Zenodo draft saved and waiting for the tarball and Publish

Release dance: content commit 73dc454 (the build id), id-bump a6fedbd,
PDFs 76b9a9d (49 and 21 pages; markers verified inside the built PDFs:
2.5-draft, 73dc454, the concept DOI, no placeholder; checker PASS, 0
failures, 41 warnings). Pushed to the private GitHub remote on
Fredrik's instruction (277b110..76b9a9d).

Staging, frozen (`~/Downloads/zeta-2.5-staging/`):

- family-theorem-v2.5.pdf, md5 427a31b82e66ef2c54aef31875c831f3
- review-package-v2.5.pdf, md5 8ee97d27c794ccb74e98163d09519075
- zeta-explorations-snapshot-76b9a9d.tar.gz, 13.9 MB, md5
  2b175978543bfae92ee038dd31c6514d (git archive of 76b9a9d; 573
  entries; verified inside the tarball: no letters/, no PLAN-HUMAN.md,
  none of the listed third-party PDFs, none of the three removed
  quotations)

Zenodo: new-version draft 24264790 of the record, saved, not
published. Filled in Chrome: version 2.5-draft; publication date
2026-11-16; the description (the 2.5 paragraph prepended, the Lean
sentence and the Files paragraph replaced, as in
audit-25/zenodo-description-25.md); both PDFs uploaded through the
form (Zenodo's md5 display equals the staging hashes); related works
(cites arXiv:2609.27808, arXiv:2608.16034 and
10.5281/zenodo.23070759; is cited by arXiv:2608.16034 and
10.5281/zenodo.23070759; references 10.5281/zenodo.22096771). The
draft read back from Zenodo's API agrees field by field. The record
title was already the manuscript's title. Remaining, Fredrik's: drag
the tarball into the draft, compare its md5, click Publish.

The description draft in the repository was corrected in two places
after the snapshot was cut (the involution argument is in both
versions of arXiv:2608.16034; the snapshot's file name), so the
snapshot carries the earlier wording of that draft and the record
carries the corrected one.

## 2026-11-16 00:16 — Zenodo 2.5-draft PUBLISHED: doi:10.5281/zenodo.24264790

Fredrik dragged the tarball and clicked Publish. Read back from
Zenodo's public API: record 24264790, version 2.5-draft, publication
date 2026-11-16 (record created 2026-11-15T23:15:18 UTC), concept DOI
10.5281/zenodo.21980224, which now resolves to it. Files on the
record, md5 equal to the frozen staging: family-theorem-v2.5.pdf
(427a31b8…), review-package-v2.5.pdf (8ee97d27…),
zeta-explorations-snapshot-76b9a9d.tar.gz (2b175978…, 13.9 MB). Six
related works as entered. README's deposit paragraph updated.

What this deposit makes public: the corrections of 2.4.2–2.4.8, which
had never been deposited; the record of both Hua–Yang papers with the
order of events, their version 1 first; Johns's unconditional result
and the status of Part II after it; the rebuild and audit of his Lean
formalization; and the audit trail of 15–16 November, including the
errors found in our own corrections.

Open after the deposit (PLAN A++++++): the redaction pass over
letters/ and PLAN-HUMAN.md with Fredrik; the letter to Johns (draft
only); the endorsement requests (drafts only); ChatGPT's
arXiv-fitness report, to be archived and assessed; the arXiv edition
(Part I alone), which needs Fredrik's decisions of 5/9 and 7/9.
CLAUDE.md's "Current arc" still describes 20 August and has not been
edited.

## 2026-11-16 00:17 — ChatGPT's arXiv-fitness report archived; first reading only

external-review/arxiv-andringsforslag-v25.pdf (twelve pages, Swedish),
with a first reading in external-review/openai-critique-arxiv-v25.md.
Verdict: a larger revision before an arXiv submission; Part I alone is
the right starting point, as a contribution to proof and estimates for
a family already treated. It lists six local corrections in Part I of
the deposited text (a decimal used as a definition; "L-independent"
said of a quantity that depends on L; "fully uniform in τ"; ≍ where
only an upper bound is proved, in Proposition 7.1; "non-vacuous" said
of nominal thresholds; "unchanged" said of a constant that changes in
the Montgomery–Taylor variant) and four proof checks. None is a claim
that Theorem 1.1 fails. Nothing has been verified yet; that is the
next piece of work (PLAN A++++++), with a 2.5.1 if any item is
confirmed.

## 2026-11-16 01:24 — Night shift, task 1: Version 2.5.1 prepared, uncommitted

Fredrik chose three night tasks, in sequence (PLAN A+++++++): 2.5.1,
Johns's certificates, the Alpöge–Furman remark. This is the first.

A hostile Fable referee read the deposited 2.5 against the six local
points and the four proof checks of the external report
(audit-25/REVIEW-251.md). Nothing fatal for Theorem 1.1. All six
points confirmed, and more: the ≍ of Proposition 7.1 is not only
unproved but fails in a model; the bound for E_2 in B.6 was asserted
without a derivation and its supremum was over too small a range; five
sentences of Appendix D called things unchanged that change; an
intermediate identity in Section 3 was false; the archimedean bound of
B.3, Step 6 was unproved as printed. Table 2 was recomputed and no
threshold moves.

The same referee drafted the corrections as a patch against a copy
(29 hunks), with new mathematics in B.6 (the E_2 chain) and B.3 (a
Binet bound). A second Fable reader, who had not written it, verified
it: the new mathematics is sound; eight findings, the first of them a
digit of I_b rounded up in the very hunk that corrected the rounding.
All eight applied. I read the whole patch before applying it. The
review package follows in seven places.

Gates: the freeze check reports exactly the twelve intended blocks
and one new display; lint identical to 2.5; checker PASS; 50 and 22
pages. Record: audit-25/CHANGES-251.md. Stamps 2.5.1-draft with
@@BUILD@@. Nothing is committed; the release dance and the deposit
are Fredrik's to order.

One agent run stopped on a server error (HTTP 529) and was resumed
from its transcript.

## 2026-11-16 02:12 — Night shift, tasks 2 and 3: two-sided enclosures of Johns's constants; the Alpöge–Furman weights

**Task 2.** The recomputation of Johns's eleven constants was already
done on 15 November (pc_check.py); I proposed it again without
remembering that. New instead: `johns-assessment/scripts/pc_enclosure.py`
proves an upper bound for p(β; F₁) as well as a lower one, from the
positive semidefiniteness of the form (min(|u|, 1) = 1 − Λ(u)) and a
duality step, with a piecewise linear test function and exact rational
arithmetic. Result: 0.9322826239 ≤ p(2; F₁) ≤ 0.9322827087, and
enclosures of width about 10⁻⁷ for the κ-column of his Theorem 1.4;
the Montgomery–Taylor constant lies in the β = 1 enclosure. So the
constant of his Theorem 1.1 cannot be raised by a better profile. A
hostile Fable reader found argument and computation correct (an
independent implementation agrees with Q as exact fractions) and one
defect: the log printed decimals rounded to nearest, so several
printed endpoints were on the wrong side of the proved rationals. The
script now rounds outward. Record: johns-assessment/README.md §2.5a.

**Task 3.** Scouting by one Fable agent, verification by another
(af-remark-72-scouting.md, af-remark-72/). Granting Johns's written,
unformalised Lemma 6.5 and Theorem 5.16, his Gauss route applies to
w_η = (1−u)²·1_[η,1]; the functional R_w is 16π²/125 exactly (proved,
recomputed independently); a short lemma removes the cut-off; the
weighted proportion for the weights (1 − q/Q)²·q/φ(q) is at least
0.841264 (distinct: 0.920632). For the weights (1 − q/Q)² without
q/φ(q), positivity gives 0.794203 and 0.897101. Johns's own Table 5
has the row with 0.841248 and R_w marked computed, and no theorem;
his §8.6 reports about 0.805 for the other normalisation.
Alpöge–Furman's 1.263 agrees with 16π²/125, an additive Farey
constant; their remark fixes neither q/φ(q) nor the normalisation, so
their 0.811 and 0.905 are neither confirmed nor refuted. Four
sentences of the scouting draft overstated this and were corrected
after the verification. Nothing of this is in the article.

**State at the end of the night.** Uncommitted in the working tree:
Version 2.5.1 of both documents (stamps with @@BUILD@@), audit-25/
(CHANGES-251, REVIEW-251, BATCH-251-NOTES, scripts-251/),
johns-assessment/ (README §2.5a, pc_enclosure.py and its log),
af-remark-72-scouting.md and af-remark-72/, PLAN, this log. Decisions
for Fredrik: release and deposit of 2.5.1; whether the enclosure and
the Alpöge–Furman note go into the letter to Johns.

## 2026-11-16 07:54 — A note of our own on the Johns results: two prior-art hits, one result left standing

Fredrik asked for the two results of the night to be written as a note
of our own, with priority over the release of 2.5.1. The prior-art
check made before drafting changed the picture. Nothing is committed.

**Not new, 1: the two-sided bound at support 2.** K. Sono (Bull. Aust.
Math. Soc. 93 (2016) 19–30, Theorem 1.1, Remark 1.2(2)) has the exact
value 0.93228262… of the extremal problem with a proof of optimality
by reproducing kernels. Johns cites it and states that the constant is
not new (in his introduction). Read in the journal PDF. The night's
verification checked that the enclosure is correct, which it is, and
did not ask whether it was known; my morning report to Fredrik
presented it as new, and that was wrong.

**Not new, 2: the Farey constant.** Di Ye, doi:10.5281/zenodo.24052963,
deposited 8 November 2026 (unrefereed, AI-assisted), proves
max x² Σ_{k<1/x} φ(k)(1 − kx)² = 8/125 at x = 2/5 (Theorem 3.1), states
16π²/125 with the identification of Alpöge–Furman's constant ((6.2),
introduction), and has 8π⁴/375 and π⁴/48 for primitive characters
((6.3), (6.4)); the second is the constant our scouting note marked
conjectural. Read in the deposited PDF. Found by an Opus literature
agent and then checked against the source. Ye cites a preprint of
O. D'Souza on simple zeros of primitive Dirichlet L-functions averaged
over moduli q ≤ Q, with a Lean development; not read, and not in the
literature sweep of 15 November.

**New as far as the search goes: a closed form at every support.** For
1 ≤ β ≤ 2 the minimiser of the extremal problem with form factor
min(α, 1) is a cos(x − α) + b sin(√3(x − α)) on [0, β − 1], its
reflection on [1, β], and cos(√2(x − β/2)) between, and

    p(β) = (10 − β)/6 − (4a cos α − cos μ)/(3(4a sin α + √2 sin μ)),

α = (β − 1)/2, γ = √3 α, μ = (2 − β)/√2,
a = (√3 cos μ cos γ − √2 sin μ sin γ)/(√3 cos α cos γ + sin α sin γ).
β = 1 is Montgomery–Taylor, β = 2 is Sono's constant in the shorter
form 4/3 − cot(1/2)/4 + tan(√3/2)/(12√3); the values between are the
κ-column of Johns's Theorem 1.4. Numerical check at 40 digits at nine
supports: A f constant, f > 0, formula equal to quadrature, inside
every exact enclosure of the night, equal to Sono's expression at
β = 2 (extremal-note/scripts/closed_form_check.py). The proof in the
draft is mine and has not been read by anyone else. Searched without
a hit for 1 < β < 2: arXiv:1406.5462, 1211.6725, 1810.08843,
2108.09258, 2108.10238, 2109.10844, 2310.01913, 2502.05106, Ye §7 and
the citers of Sono 2016; Cheer–Goldston and
Goldston–Gonek–Özlük–Snyder not read.

**Also not found elsewhere:** the conditional proportions 0.841264 and
0.794203 for the weights (1 − q/Q)² through Johns's written proofs
(the number 0.8412 itself is in his Table 5).

**Done.** extremal-note/extremal-note.tex, first draft, 8 pages,
builds with three overfull boxes; Sono and Ye credited;
extremal-note/README.md records the prior-art check;
johns-assessment/README.md §2.5a and af-remark-72-scouting.md carry
dated corrections; PLAN section A++++++++.

**Not done, and waiting for Fredrik's decision** on whether the
reduced note is deposited or the closed form goes into the letter to
Johns only: hostile verification of the draft, prose lint, layout.
Lesson: a hostile verification of correctness is not a prior-art
check; before anything is called new, search for it, and check what
the source itself cites for its constants.


## 2026-11-16 12:32 — The note is not deposited; closed form verified; letter to Johns drafted

Fredrik's decision (12:06, on the recommendation given with the
prior-art report): the reduced note is not deposited as a record of its
own; the closed form and the conditional proportions go to Johns by
letter, and `extremal-note/` is the working paper behind it.

- **Hostile verification (Fable, two rounds, `extremal-note/REVIEW-1.md`).**
  Round 1: Theorem 1 survives. Every step re-derived; A f constant,
  f > 0 and the formula confirmed at 18 supports at 40 digits in code
  of the referee's own; M(beta) reproduced at 14 supports by two
  methods that do not use the closed form (Rayleigh-Ritz with the dual
  bound, and structure-free step functions with Richardson), agreement
  1e-12. The statement stood behind: f_beta/int f_beta is the unique
  minimiser among all real L^2 functions on [0, beta] with integral 1,
  signed ones included. The conditional proposition (Proposition 4 in
  the compiled numbering) follows from Johns's statements as stated,
  constants recomputed. Ten findings, none fatal: Johns's p(C) is his
  (1.3), not (1.2); "only" at t = 2/5 is not in Ye's Theorem 3.1; the
  list of assumed statements was incomplete; the remark on Sono needed
  the reduction from complex to real h; six cosmetic. Also from the
  referee: Sono's constant equals 4/3 - cot(1/2)/4 +
  tan(sqrt3/2)/(12 sqrt3) identically (two one-line trigonometric
  identities; checked by hand here as well), and part (a) at fixed eta
  is the last assertion of Johns's own Theorem 1.2.
  Round 2 (the corrections and the letter text re-read by the referee):
  no fatal finding; three small points on the note and six wording
  points on the letter, all applied. The three on the note were applied
  in the referee's wording and have not been read a third time.
- **D'Souza's preprint read** (github Oliverds321/simple-zeros, release
  1.0, October 2026; through a fetch agent, TeX sources, in part): the
  unweighted family q <= Q, 0.7235 with no hypothesis and 0.9059 given
  two published zero-density estimates stated as hypotheses; polynomial
  profiles with exact rational values; AI-produced by its own statement.
  For the kernel min(|alpha|, 1) it quotes only the decimal at
  bandwidth 2. It cites neither Johns nor Hua-Yang nor this project.
  Rows for it and for Ye added to `literature-sweep-2026-11.md`. It
  bears on the prior-work section of the arXiv edition (the
  natural-weight family) and has not been assessed.
- **Letter to Johns**: text in `letters/johns-letter.md`, Gmail draft
  created (new message, working paper attached), not sent. Five items:
  the rebuild and kernel replay; the constants; `grep -P` in `audit.sh`
  and the two unbuilt files; the closed form with the seven values for
  his table; R_w = 16 pi^2/125 for the (1-u)^2 row of his Table 5 (Ye)
  and what his Theorem 1.2 then gives. The second item is smaller than
  the morning report said: his Table 5 already has >= 0.841248 for that
  row, with R_w computed in floating point; the addition is the exact
  constant and the passage to all q < Q.

Timestamps: three times today a time was written from memory and was
ahead of the clock by five to six minutes (12:10, 12:30, 12:35 written
at 12:09, 12:24, 12:30); each corrected in the same sitting. The times
now in the files are from `date`.

Nothing is committed. Open: Fredrik reads and sends the letter; 2.5.1
waits for his word as before.

## 2026-11-16 23:16 — Letter to Johns sent

Fredrik sent the letter to N. Johns on 16 Nov at 13:56 (seen in the
Sent folder; text as in `letters/johns-letter.md`, working paper
attached). Before sending he struck the sentence saying the work was
done with Claude; the attached note states it in its method section.
No reply as of this entry. The closed form has no public timestamp of
ours: the note is not deposited (decision of 12:06).

Nothing is committed. 2.5.1 waits for his word as before.

## 2026-11-16 23:36 — Package for a directed external review of 2.5.1

Fredrik asked whether 2.5.1 needs an external review before release.
Answer given: not as a gate, but a narrow one is worth it, because the
second reader's eight last corrections were read by nobody else, both
readers were of one model family, and two numerical values (the
supremum of the archimedean remainder, a at L = 6) are quadrature and
grid values. He said yes.

Package in `~/Downloads/chatgpt-review-251/` (outside the repository):
the 2.5.1 PDF built from the working tree (50 pages, build id still
the placeholder), the deposited 2.5 PDF, the complete diff of the two
sources, the eight changed displays, tables and statements before and
after (extracted mechanically; a statement containing a changed
display is shown once), the reviewer's own report of 15 November, and
the 10 August source preprint. Prompt archived as
`external-review/openai-review-prompt-v251.md`: four tasks (its
R1-R6 and residual instances; the new mathematics B1-B8; five numbers
to recompute; regression D1-D5, among them whether l >= 63 is implied
by the thresholds as they stand). The prompt states no verdict of
ours on any item.

Not done: nothing in the prompt's item list was re-verified by me
while writing it. The returned report is to be checked item by item
before anything is adopted (assessment to
`external-review/openai-critique-v251.md`). Nothing is committed.

## 2026-11-16 23:53 — The external review of 2.5.1 is back and assessed

Fredrik ran the package and saved the report. Raw report archived as
`external-review/openai-report-v251.md`; assessment in
`external-review/openai-critique-v251.md`. Its result: 20 of 24 items
CORRECT, among them the new bound for E_2 (reconstructed
independently), Binet's 0.36, l >= 63 and that no threshold moves.
Each finding that asks for a change was checked at source and its
numbers recomputed:

- changed text: Section 4 still calls b "q-independent" (it depends on
  q through L); D.7 prints the truncation a = 0.7636 as an equality;
- unchanged text: D.7 says the Montgomery-Taylor budget is the larger
  "exactly when" log log q > 3.1005, which is the crossing of two
  linearisations (the exact budget is larger for every lambda in
  (0, 1]; recomputed); three wording points; decimals with equality
  signs. The report is wrong on one detail: 0.31831 is 1/pi rounded
  up, not down.

Its verdicts of CORRECT were not re-derived. Nothing changed in the
text; the batch waits for Fredrik's word. Nothing is committed.

## 2026-11-17 00:13 — Last batch for 2.5.1 applied and read twice

On Fredrik's yes (16 Nov 23:54). Eleven edits from the assessment of
the external review, then a hostile Fable reader who had not written
them (`audit-25/REVIEW-251-BATCH2.md`). Round 1: no edit false as
printed; five follow-ups, among them a wrong digit in D.5 that the
new A8 text exposed (0.0058341 for 0.0058340...), two places that
still carried the withdrawn claim about b (D.7 and the review
package), and my "to first order" for the A7 shift, which claimed more
than the formula gives (it is 3 to 6 per cent below the actual shift).
Round 2: the fourteen follow-up edits all CORRECT; two dotted
roundings found and fixed. The change record is the new section of
`audit-25/CHANGES-251.md`.

The one piece of new mathematics: Appendix D.7 now proves that the
budget of the Montgomery-Taylor variant exceeds that of the flat
profile for every lambda in (0, 1] (a series with positive
coefficients), where 2.5 asserted a crossover at log log q = 3.1005.
Rederived by the reader from the article's definitions.

Gates: checker PASS, lint unchanged, both documents build (50 and 22
pages). Backups of the sources before the batch are in the session
scratchpad (`batch251b/`). During the gates I swapped the source file
for its pre-batch copy for about two seconds to compare checker
warnings while the reader was running; the reader confirmed that the
file it read equals "before + diff".

Running in the background at the time of this entry: the assessment
of O. D'Souza's preprint (PLAN box of 23:56). Nothing is committed;
the release of 2.5.1 waits for Fredrik.

## 2026-11-17 00:22 — D'Souza's preprint assessed

`dsouza-assessment/README.md`, by one Fable reader working alone on a
read-only clone (tag v1.0, commit c8fee8e, 3 October; GitHub release 5
October); nothing built or run from the repository. Not read by a
second reader. I read its Sections 6 to 8 and the "Not done" list; the
rest I know from its summary.

- Statements: unweighted family of all primitive characters of modulus
  1 < q <= Q, T = (log Q)^{r_0+eps}, r_0 >= 3. Theorem 1.1: 0.7235, no
  hypothesis. Theorem 1.2: 0.9059137927 - c (log Q)^{-theta} given two
  zero-density estimates (Jutila 1977; Montgomery, in Bombieri's
  Asterisque 18), which the reader found to be published theorems in
  the form used, read at the statement pages; they are hypotheses
  because they are not formalised.
- Constants: both recomputed in exact rational arithmetic
  (dsouza-assessment/scripts). The kernels are not min(alpha, 1)
  throughout: Theorem 1.1 uses Johns's F_C with C = pi^4/18, Theorem
  1.2 uses min(alpha, 1) up to 2497/1500 and a constant beyond.
  Consistent with our closed form; the preprint has no closed form and
  no intermediate support for min(alpha, 1).
- No error found that touches either theorem. The Lean development was
  read statically (no axiom, 29 sorry-declarations none of which
  reaches the headline theorems by a name-based scan); not rebuilt.
- For this project: Theorem S is not implied but is overtaken in value
  for lambda < 1.882 by an unconditional result in the neighbouring
  family; the obstruction paragraphs of Part II and of part2-note.tex
  are outdated (his assembly needs o(1) against the diagonal, not a
  power saving), not contradicted. The predecessor (0.7212, first
  commit 17 Aug 23:14 UTC) precedes Alpoge-Furman's Remark 7.2. Part I
  is untouched.

Not done by the reader: the predecessor's proof sections, three lemmas
line by line, any prior-art search for the density route. Decisions
for Fredrik are a PLAN box. Nothing is committed.

## 2026-11-17 22:44 — PLAN.md rewritten by theme; the old plan archived

At Fredrik's request. The old PLAN.md (2336 lines, 61 open boxes,
sections A to A++++++++ and some thirty dated sections) is now
PLAN-ARCHIVE.md, unchanged except for a closing header, so that
references such as "PLAN A++++++" in this log still resolve. The new
PLAN.md (161 lines, 21 open boxes) has the process rules first, then
the open work by theme: release of 2.5.1, the arXiv edition, Part II,
records and communication, Lean, maintenance, parked lines, and a
list of boxes proposed obsolete. Every one of the 61 open boxes is
accounted for with a pointer to its archive line: carried over,
merged into a larger box, parked, or proposed obsolete with a reason.
Nothing was ticked in the archive; the obsolete list waits for
Fredrik's confirmation. Checked against the repository while sorting:
the source md5s are in the manifest, lemma44_total_sharp exists, the
Lemma 4.4 <-> (R5) question became Proposition 7.2, and "external
adversarial review" is no longer in the manuscript.

## 2026-11-17 22:47 — Obsolete boxes of the old plan confirmed

Fredrik confirmed the list of boxes proposed obsolete ("ok"). The
section is removed from PLAN.md; the boxes stay as they were in
PLAN-ARCHIVE.md, which is closed. The 11 entries, with the reasons
given:

- archive L232: verify ChatGPT's arXiv report R1-R6. Done in 2.5.1.
- archive L382: decide a 2.4.x deposit. Overtaken by 2.5.
- archive L1685: Lean-inventory update. Shipped in 2.5 (Appendix A.5).
- archive L1479, L1838: the Part II split decision. Decided 24/8 and
  again 15/11 (the split is for the arXiv edition).
- archive L1958, L1991, L2002, L2099, L2103: the G1 brief, the Monday
  reads and the Monday Fable order of 16-17/8. G1-G3 became
  Propositions 7.1-7.3 with proofs.
- archive L599, L601, L2320: the cloud routine for a Goldston/Suriajaya
  reply on 18/8, refreshing that draft, and citing AF26 in it. The
  August outreach is closed.
- archive L903: pin the source md5 (done, THIRD-PARTY-MANIFEST.md) and
  the CLLR-circle note (overtaken by Part II's status).
- archive L427: wire the sharp case into lemma44_total. Done as
  lemma44_total_sharp (lean/ZetaGap/ZetaGap/Lemma44.lean).
- archive L431: "external adversarial review" in the manuscript. No
  longer in the text; the rule is process rule 7 above.
- archive L1628: whether the Lemma 4.4 <-> (R5) pair is well founded.
  This became (G2), now Proposition 7.2; the text proves the
  dependency graph acyclic (Section 7, the paragraph on (R5)).
- archive L437: v2.5 amendment or separate note for the height-axis
  results. Overtaken by Hua-Yang v2; see Parked.

The height-axis line (PLAN.md, Parked) is not decided by this.

## 2026-11-17 23:05 — Devin-Fiorilli-Sodergren (2025) read

`dsouza-assessment/DFS-2025-reading.md` (Opus, one reader; arXiv
2210.15782 v1 read in full, journal version not read). ILS family of
holomorphic newforms of prime level, one-level density, unconditional
support up to 1 + sqrt(3)/2 (weight 2) beyond ILS's 3/2, by a hybrid
zero-density estimate averaged over moduli (its Theorem 4.1, after
Iwaniec-Kowalski 10.4) for the auxiliary Dirichlet L-functions that
the Kloosterman sums produce. A precedent for the idea of replacing
RH by density over moduli, in another family, and not its origin (it
credits Kowalski-Michel 1999 and Baier-Zhao 2008); not a precedent
for D'Souza's step at sigma near 1 (an o(1) assembly with the
log-free Jutila estimate). D'Souza uses its Theorem 4.1 in neither
theorem, only in a remark. Nothing in our Part II is contradicted;
the reader recommends citing DFS and Kowalski-Michel at
family-theorem.tex 2098-2104, and opening Drappeau-Pratt-Radziwill
(2023), which treats Dirichlet L-functions. Opened as a PLAN box and
started.

## 2026-11-17 23:10 — Drappeau-Pratt-Radziwill (2023) read

`dsouza-assessment/DPR-2023-reading.md` (Opus, one reader; arXiv
2002.11968 v2 read, v1 and the journal text not). Unconditional
one-level density at the central point for all primitive characters
to moduli q ~ Q, support (-2 - 50/1093, 2 + 50/1093), by primes in a
fixed residue class to moduli near Q (Heath-Brown identity, dispersion,
Deshouillers-Iwaniec); no zero-density input. It cannot feed our
pair-correlation statement (the reader's argument; two of its three
points are its inference, not checked against our notes), D'Souza
does not cite it, and it does not bear on Part I. Proposed citations,
with wording in the file, wait until the Part II revision is settled
and until Kowalski-Michel and Baier-Zhao have been read: DPR at
part2-note.tex 765-770, DFS with Kowalski-Michel at family-theorem.tex
2098-2104 and part2-note.tex after 744.

## 2026-11-17 23:14 — Hua-Yang comparison: nothing in Part I is both substantive and ours

`repositioning/HUA-YANG-COMPARISON.md`, by a Fable reader who had not
worked on the text, from the five sources read in full before our own
assessments. One reader; not read by a second. Verdict: every
component of Part I has a counterpart in Hua-Yang's companion
(arXiv:2609.27808, stamp 18 Aug) or their version 2 (24 Aug), most
with the same statement and several with the same proof; Lemma F's
statement and the family Cauchy-Schwarz decoupling are in their
version 1 (17 Aug, 03:01 UTC), before our first deposit. Theorem 1.1
is a strict special case of their results (2/3 against 0.6725, one
height against a range). What is ours: explicit constants whose only
consumer is a threshold table the paper calls nominal, Corollary 1.2
(routine), a partial Lean formalisation, and the historical fact of an
independent derivation. Its recommendation: no arXiv paper from Part
I; a short note only after the thresholds are made effective.

Checked by me at source: the companion's Lemma 6.2 (family L^2 density,
the statement of our Lemma F) and Lemma 6.3 (family end effects, our
Proposition 7.1/B.6, with the same lattice-tail and sigma(t) bounds
and the same Delta > 2T split as the E_2 derivation added in 2.5.1),
and its Corollary 2.3 (0.6725007... at polylogarithmic heights). The
other pairings are the reader's.

Two consequences opened as PLAN boxes: the 2.5.1 text must cite the
companion's Lemmas 6.2 and 6.3 where it proves the same things; and
the reader's observation J1 on the rate needs a hostile reader before
anyone uses it. The reader also lists twelve disagreements with our
own assessment files and decision memo. The decision on the arXiv
edition is Fredrik's.

## 2026-11-17 23:19 — Three numbers certified by interval arithmetic

The TwinPrime session (Fredrik's sibling project) wrote Arb ball
certificates (python-flint 0.9.0, own code, 128-160 bits) for the
three values that were floating point only: I_b in
[7.0298584066e-3, 7.0298584067e-3) with C_rho^2 <= 6.56e8 and
1.05^2 C_rho^2 <= 7.24e8; the supremum of the archimedean remainder of
Proposition 7.3(b) <= 0.02981 on |tau| >= 1 (compact part [1, 20] by
bisection, tail by Binet's formula; the location of the maximum is not
certified); a(6, 1) in [0.7636, 0.76363), 1/a(6, 1) <= 1.31,
a(2.3745, 1) >= 1/2. Files: /Users/pruzze/Dev/TwinPrime/zeta_certs/.
A hostile Fable reader here (audit-25/CERT-REVIEW.md) reran the
scripts from a copy (identical logs), re-derived the tail argument and
the C3 reduction, checked python-flint's comparison semantics and that
the known FLINT 3.6.0 polynomial bug is not on the path: all three
RIGOROUS, no fix needed; non-blocking remarks passed back. The text of
2.5.1 does not yet say "certified"; that is a PLAN box.

## 2026-11-17 23:21 — D'Souza assessment read a second time

`dsouza-assessment/REVIEW-2.md` (hostile Fable reader; own exact
recomputation of every constant, own Lean scanner, both clones'
history). Everything the assessment says about the preprint stands.
Four corrections, now noted at the head of the assessment: our
obstruction sentence at family-theorem.tex 2098-2104 is scoped and
not outdated; "his Theorem K gives the pure kernel below 5/3" is an
inference; the 17 August predecessor claimed 0.72128, certified only
on 24-25 August, with its hypotheses at lambda > 1 resting on a
file-level audit; the predecessor's own headline Lean theorems depend
on one sorry. The crossing lambda = 1.882 with Theorem S's H_2 = 1 -
1/(3 lambda^2) is confirmed.

## 2026-11-18 00:13 — Verification read of arXiv:2505.18712 (Sodergren et al.)

At Fredrik's request. `external-review/cdfms-2505.18712-reading.md`
(hostile Fable reader; v1 only, no journal version found). Theorems:
unconditional support 15/8 for Maass newforms of prime level, Theta_k =
2 - 1/(5k-2) for the ILS family, support 2 under a twisted density
conjecture. Every exponent recomputed exactly; the support comes from
two linear constraints meeting at sigma = 15/8. One candidate ERROR
that does not affect the results: the coefficient 2/(N+1) in Lemma
2.2 (the reader finds about 1/(N+1), from the Fourier coefficient of
the Gram-Schmidt oldform), plus typos (one meaning-changing in Lemma
4.2) and questions. Not reported to anyone. A second reader is trying
to refute the Lemma 2.2 claim before it is called an error.

## 2026-11-18 00:24 — Lemma 2.2 finding confirmed; letter to Sodergren drafted

A second Fable reader tried to refute E1 and confirmed it
(`external-review/cdfms-E1-second-check.md`): it derived the oldform
weight from first principles before reading the first argument, found
(N+1)/((N+1)^2 - N lambda(N)^2), which is ILS (2.52) at prime N and the
form of the authors' own DFS2 Lemma 2.3, and found no convention under
which 2/(N+1) holds; both uses downstream need only O(1/N). The Lemma
4.2 wording (phi for phi-hat) also confirmed. Letter drafted in Swedish
on Fredrik's yes (`letters/sodergren-cdfms-lemma22.md`; Gmail draft,
not sent). While checking the letter against the PDF and TeX: the
first reader's equation number for the total mass was wrong ((2.10),
not (2.9)) and several of its page numbers were off by one, so the
letter cites lemma and equation numbers only; one typo item was
dropped because the display follows Iwaniec-Kowalski.


## 2026-11-18 10:29 — Letter to Sodergren sent

Fredrik sent the letter on arXiv:2505.18712 (Lemma 2.2 coefficient,
Lemma 4.2 wording, minor items) from the Gmail draft. Recorded in
`letters/sodergren-cdfms-lemma22.md`; PLAN box ticked and a box added
for a reply. The readings stay export-ignored until the authors answer.

## 2026-11-18 22:22 — Relevance reading of Zhang (2001): not relevant

Tip relayed by the TwinPrime session. An Opus reader wrote
`external-review/zhang-2001-reading.md`. The paper concerns the
horizontal distribution of zeros of zeta' near the critical line, for
zeta only. It uses the Levinson-Montgomery 1974 count but not the
Levinson mollifier, and says nothing about proportions of simple zeros
on the line. Nothing found transfers to L(s, chi), character families
or our height range. Verdict: neighbouring field, not to cite. Caveat:
the full text was not read (no arXiv version; the publisher page sat
behind a bot check). The verdict rests on the zbMATH review and four
citing papers. The neighbours: Zhang 1985 (zero density for zeta) is
not relevant; arXiv:2211.02515 is unconfirmed and not to be cited.

## 2026-11-19 08:51 — J1 verified: an explicit rate

Three Fable readers.
(a) audit-25/J1-derivation.md: with lambda(q) = 1 - C loglog q/log q,
C >= 2 + eps0, the proof gives 2/3 - (2/3) C loglog q/log q
- (27/32)(1 + eps0/4)^2 (log q)^(-eps0) - O(1/log q), and the
Montgomery-Taylor analogue; 13 local changes.
(b) audit-25/J1-hua-yang-uniformity.md: HYC admits the same rate for
C_MT after an uncomputed uniformity check it disclaims; HY2 does not
(multi-page re-derivation); neither paper displays a rate at C_MT.
(c) audit-25/J1-hostile-check.md: CONFIRMED WITH CORRECTIONS. A5 holds
for every q >= 20 at C = 2 + eps0. B.7 exponents corrected. New A7
roots 10^313.0/10^147.5/10^70.5. A2/A3 acquire small-q roots. Sono's
0.6044 is reached near 10^52, not 10^81905. Nine further sites,
including the review-package mirror. No Lean statement changes.
Comparison file annotated. Carrying it into 2.5.1 is proposed, not
started (2.5.1 on hold).

## 2026-11-19 19:15 — J1 carried into the 2.5.1 draft

Fredrik: yes. An Opus editor replaced lambda(q) = 1 - 1/loglog q by
1 - C loglog q/log q, C >= 2 + eps0 (36 article sites plus the review
package mirror and a Lean docstring; thresholds recomputed with
audit-25/scripts/chainD_recompute_J1.py, which first reproduces the old
roots). New A7 thresholds 10^314/10^148/10^71. One Hua-Yang sentence
in Section 2: neither paper displays a rate at the Montgomery-Taylor
constant; the companion's estimates give one after a uniformity check
it does not make. A hostile Fable second reader
(audit-25/REVIEW-J1-BATCH.md) recomputed every number independently:
ACCEPT WITH FIXES; four small fixes applied; the hostile check's four
divergent numbers were wrong, the editor's right. Gates PASS. 2.5.1
remains on hold.

## 2026-11-20 00:37 — 2.5.1 draft: Hua-Yang citations and certified values

Fredrik: yes. The Arb certificates were copied into the repo
(audit-25/certs/, with MD5SUMS; the source directory in the TwinPrime
session is not versioned). An Opus editor cited [HY26b, Lemma 6.3] at
B.6 and Prop 7.1 and [HY26b, Lemma 6.2] with HY v1 at Lemma F, and
restated the three values as certified enclosures or bounds at every
use (ten sites), with the location named once. A hostile Fable reader
(audit-25/REVIEW-HYC-CERT-BATCH.md): ACCEPT WITH FIXES; the three fixes
applied (sameness instead of "follows the argument of"; narrower HY v1
equation references; an Arb bibliography entry). The review package's
"at most 0.02980" was false and is now 0.02981. Gates PASS. 2.5.1
remains on hold. (Commit 1df7a6c carried the tex and part of this
record; a script error left the rest for the next commit.)

## 2026-11-20 15:20 — Literature map and research leads

Fredrik asked for an extended literature search and new leads. Four
Opus researchers (simple zeros and pair correlation in families;
low-lying zeros, density, non-vanishing; critical-line proportions and
explicit work; function fields and formalization), then a report
writer: repositioning/LITERATURE-AND-LEADS-2026-11.md, notes in
repositioning/literature-notes-2026-11/. Main findings, at abstract
level and unrefereed: after AF26 the zeta constants moved past
Montgomery-Taylor (Knausgard 0.67353/0.83900; Lamzouri, Wang,
Cobeli-Zaharescu); nobody has ported those gains to the prime-modulus
family; no 2026 proportion has an explicit threshold; Fabbian (Zenodo)
claims the Montgomery-Taylor constant for Petersson-weighted weight-2
newforms of prime level. Nine ranked leads; the top three are gated by
reading Knausgard, Lamzouri and Hiary-Zhao at the source.

## 2026-11-20 16:18 — The RH/GRH claim at alpo.ge: archive read, not built

Fredrik pointed to http://alpo.ge/remark.pdf (created today 13:52
CET; no author name in the file): a claimed proof of RH and GRH with
Claude, presented only as Lean. On his yes the 14 archive parts were
downloaded to an isolated directory and read without building:
175,187 files, 17.4 million lines, Lean v4.33.1, Mathlib pinned. The
five final theorems state RH (Mathlib's `RiemannHypothesis`) and GRH
for Dirichlet L-functions correctly; a text search finds no `axiom`,
`sorry`, `native_decide`, `unsafe` or kernel bypass. Whether it
compiles and on which axioms is not known. Recorded in
external-review/alpoge-rh-claim-inspection.md. No change to our own
texts on the strength of an unverified announcement.

## 2026-11-20 16:39 — alpo.ge archive: sandboxed build started

Fredrik: build it. The pinned Mathlib revision is the official tag
v4.33.1 (v4.33.0 plus a one-line toolchain bump), so Mathlib is
unmodified. Build runs in Docker container `rhbuild` under OrbStack:
no network, non-root, 14 cores, 38 GB; started 16:35. After four
minutes 95 archive files built without error (about 24 files/min;
several days if the rate holds). The container does not survive `orb
stop` or a reboot. Outcome to be recorded in
external-review/alpoge-rh-claim-inspection.md.

## 2026-11-20 20:21 — alpo.ge build: 20,456 modules, no error; disk intervention

After 3 h 45 min: 20,456 of 175,187 modules built (counted by
`.olean` files; the check-mark count in the log undercounts), no
error, 7 GB of memory. Lake's per-module `*.setup.json` files (5 to 7
MB each) had taken 108 GB and would have filled the disk within
hours. A loop outside the build now compresses the setup file of
each finished module with zstd, reversibly; details in
external-review/alpoge-rh-claim-inspection.md. The watchdog's error
test prints a harmless shell warning while the error count is zero
and works when it is positive.

## 2026-11-21 06:21 — two RH/GRH claims: status; our build slept overnight

Fredrik asked for research on a second, human-written claimed proof.
It is A. M. Masullo's "The Music of the Primes" (GRH; 940 pages by
press count), posted by R. Vakil on 20 November with the remark that
B. Conrad had been checking it for months; Vakil's own update eight
hours later reports problems found by readers, and two public
repositories describe gaps. The Lean proof from alpo.ge has meanwhile
been built in full by A. Sutherland with only the three standard
axioms and replayed by four independent checkers; our archive has the
same SHA-256 as his. Sources and what was and was not read:
external-review/rh-grh-two-claims-status-2026-11-21.md.

Our build: limited to eight cores at 22:25 on Fredrik's request; the
Mac idle-slept from 22:41 to 06:16, so the night was lost (34,052 of
175,187 modules, no error). A caffeinate process now keeps the
machine awake while the container runs. Watchdog restarted with the
error count fixed and progress counted by `.olean` files.

## 2026-11-21 07:22 — Masullo's GRH manuscript: first look

Fredrik asked to look at the second proof too. PDF fetched (940
pages; kept outside the repository). Read directly: the claim, the
structure, the overview of the deduction, and the state of the text
(Chapter 13 two pages with no theorem on the zeros; Section 12.3 a
heading with "Include section."). Two hostile Fable readers,
independent of each other: the step that carries GRH, the reduction
of the global geometric kernel to an S-local trace, is asserted in
one sentence of the proof of Theorem 12.5.1.1 and belongs to the
empty section; Theorem 11.3.2.1 fails in the case F = Q, p = 2; two
statements at the base of Chapter 11 are false. The readers were not
themselves checked. Output:
external-review/masullo-grh-first-look.md and the two reports under
external-review/masullo-first-look/, excluded from snapshots.

## 2026-11-21 13:21 - Masullo first look: correction on bearing

The first-look note said the manuscript does not touch simple zeros.
Wrong: read today, p. 522 and p. 528-533. The intended main theorem
(13.3.1.2, statement not yet inserted in the draft) is GRH for Hecke
L-functions together with multiplicity at most [F:Q] at every
non-central zero, hence simplicity for F = Q. The note
external-review/masullo-grh-first-look.md is corrected in place,
dated. The bound rests on the same unwritten step (Section 12.3) as
GRH, so the assessment of the draft is unchanged. Build at 12:19:
61,751 of 175,187 modules, 0 errors, 14 cores since 11:17 (Fredrik).

## 2026-11-21 14:07 - Masullo: the multiplicity cap and our rank-trace lemma

Fredrik asked what else the manuscript's techniques could be used
for. One Fable writer, one Opus prior-art search, one hostile Fable
verification (13 corrections, applied). Outcome, recorded in
external-review/masullo-capped-trace/ and summarised in
external-review/masullo-grh-first-look.md: over Q the intended trace
formula is GRH plus simplicity off the centre; the cap is Connes's
(1999) and counts distinct zeros unconditionally on the spectral
side; our Theorem 1.1 restates as a one-sided averaged capped trace
inequality, but the mechanism of the rank-trace lemma (second moment)
has no counterpart there; a family-averaged version of the missing
step would be "100 per cent simple" and is not feasible. By-product
under GRH: j-capped count at least 1 - 1/(6(2j-1)), elementary. A
remark for the prior-work section is possible; Fredrik decides.
Build at 14:07: 71,072 of 175,187 modules, 0 errors, 14 cores.

## 2026-11-21 15:15 - The draft is Version 2.6; Remark 3.6 on Connes's spectral realisation

Fredrik: 2.5.1 has not had an end-to-end review, so it may be
completed with what we find; and is it still a 2.5.1? Answer given and
accepted: no. The J1 batch of 19 November changes the statement of
Theorem 1.1 (rate O(loglog q/log q + (log q)^-eps0) in place of
O(1/loglog q)), of Corollary 1.2 and of the Montgomery-Taylor theorem,
and every threshold of Table 2; third digits have been review and
presentation rounds (2.4.1 to 2.4.8). The draft is renamed 2.6-draft
in both tex files and in the scope note of the review package; earlier
records and the file name audit-25/CHANGES-251.md keep "2.5.1", with a
dated note at the head of that file.

Added: Remark 3.6 at the end of Section 3 (placed there so that
Lemma 3.3, Lemma 3.4 and Corollary 3.5 keep their numbers, which the
review package cites) and the bibliography entry for Connes. I read
Connes's Section III, Theorem 1 and Corollary 2 (arXiv version,
p. 13-14) and the opening of Section VIII (p. 37) before writing it.
The mathematics is Proposition 2 (i)-(ii) of
external-review/masullo-capped-trace/note.md, hostile-verified; the
sign convention of the lift h_F and the wording are mine and are not
yet checked by a second reader. Gates: checker PASS (it failed once on
a stale PDF, as designed), both documents build, 52 and 22 pages,
prose lint shows no new hit. Not done: the presentation pass and the
release dance. Next: the cold end-to-end read.

## 2026-11-21 15:44 - Cold end-to-end read of 2.6-draft: Theorem 1.1 stands; 29 local findings

One hostile Fable reader who had not seen the text, 4,800 words:
audit-25/COLD-READ-26.md. It followed the chain of Theorem 1.1 link by
link, rederived the constraint C >= 2 + eps0 from X < q/2 and the rate
from the assembly, reproduced every threshold of Table 2, every root
of A1-A8 and about forty other printed constants, and checked the
imports against the source. No fatal finding; no site with the old
rate or bandwidth. Findings: 3 errors, 4 gaps, 9 inconsistencies, 13
minor, all outside the proof of Theorem 1.1 or local to wording.

- E1 (Appendix E, uniformity in T): the claim that the constant-factor
  class T = c (log q)^(2+eps0) is covered fails for c > pi at
  C = 2 + eps0, because condition A5 (X < q/2) moves with c.
- E2 and I1 (Remark 3.6, written today by me): one sentence overstated
  Connes's Section VIII, and the last sentence misdescribed what
  Lemma 3.2 bounds. Both corrected now; the reader found the other
  fourteen assertions of the remark correct, sign convention included.
- E3 (Part II): two printed coefficients of l^2 in D_0 omit the factor
  (1 + eps0/4)^2.
- G1-G4: two different statements under one theorem number of
  Montgomery-Vaughan; the explicit formula cited in its even form
  where the non-even one is needed; the common-window variant of the
  corollary rests on an observation, not a theorem; the absolute
  constant of Lemma 3.4 is not computed, so Table 2 is nominal (the
  text says so).

Not verified by the reader: the source's remaining proofs, textbook
theorem numbers, the Arb certificates, the Lean build, Part II beyond
its non-use by Part I. Not yet done by me: verifying the 27 remaining
findings and applying them (proposed as a batch with a second reader;
needs Fredrik's go). Gates after the remark correction: checker PASS,
52 pages. Build at 15:44: 77,445 of 175,187 modules, 0 errors.

## 2026-11-21 17:04 - Correction batch from the cold read applied to 2.6-draft; second reader ACCEPT WITH FIXES

Fredrik: run the correction batch. Three instances, none reading its
own text: a corrector (verify each finding, then the smallest true
edit, on copies), I (the whole diff, plus ten hunks for leftovers in
the review package and three small sites in the article), a second
reader on all 36 hunks with eleven mandates.

- 25 of the 29 findings corrected; M3 and M6 rejected (the printed
  inequalities are true: log L < loglog q under A5, and
  L(L+2) <= q - 2); M1 by design; M12 queued, not executed (mirrored
  statement of Corollary 1.2).
- The round's new error, as every round so far: the correction of I3
  said the source uses w <= L/8 "at two places"; the second reader
  read the source's Sections 2-6 in full and found a third, silent use
  (a >= 1/2 in its Proposition 4.2). The conclusion survives: L >= 4
  suffices at w = 1, so condition A3 stays and the edit queued on
  7 September (raise A3 to L >= 8) is withdrawn.
- A second catch: Remark 1.3 gave C >= A for the common-window variant
  without saying that this is the weighted form; in the unweighted
  form the factor 2^A exceeds pi and needs C >= A + 1 (the E1
  computation).
- The provenance paragraph of Section 8 now matches the records
  (Versions 2.4.2 to 2.4.4; constants "that the text determines").

Gates: checker PASS, both documents build (53 and 22 pages), no
blocklist hit, mirrored statements token-identical. Records:
audit-25/BATCH-26-NOTES.md (with my addendum), REVIEW-26-BATCH.md,
batch-26-applied.diff, scripts-26/, CHANGES-251.md (new section),
repositioning/SANCTIONED-EDITS.md (new entries). Open: the book
theorem numbers (G1), two historical sentences in the review package,
two overfull vboxes. The second reader's six fixes and my five
missed-site edits have not themselves been read by another instance;
they are the reader's own replacement texts and mechanical
substitutions. Build at 17:04: 82,126 of 175,187 modules, 0 errors.

## 2026-11-22 23:35 - alpo.ge build stopped at 117,349 of 175,187 modules; the public verification has overtaken it

Fredrik decided to stop the build. State at the stop (23:35): 117,349
of 175,187 modules, no error line, no axiom audit. The container had
been paused from 12:17 to 23:25 while the laptop travelled and ran on
four cores for the last ten minutes.

Why it no longer adds anything: on 21 November the Lean and Mathlib
communities certified statement and proof of Mathlib's
`RiemannHypothesis` (joint statement, endorsed by the Lean FRO and the
Mathlib Initiative), and Sutherland added his own sandboxed `lake
build` on a second machine, with 175,186 of 175,187 compiled files
identical to his manifest. Both pages were read by a subagent, not by
me. The statement covers RH only, not the Dirichlet L-function
theorems, and no human-readable account of the proof exists yet.
Masullo: nothing new on Vakil's page; a report that the manuscript is
under major revision was seen as a search summary only.

Recorded in external-review/alpoge-rh-claim-inspection.md (outcome:
stopped, not completed; what the partial run does and does not
establish). Kept: the stopped container and the volume rhbuild-vol
(289 GB) until Fredrik says whether to delete them. Mistake of mine
at the pause: one command also created an empty volume under a
mistyped name; removed at once, the build volume untouched.

For our texts nothing changes today: 2.6-draft mentions neither
claim. If the Lean proof is accepted, the arXiv edition needs a
paragraph (the on-line part of Theorem 1.1 becomes automatic;
simplicity does not follow from GRH).

## 2026-11-23 01:05 - After GRH: a candidate theorem, 0.6792 simple zeros in the prime-modulus family under GRH

Fredrik asked for the night to be used on what the certified Lean
proof makes possible. Five agents, records in after-grh/ (excluded
from snapshots), synthesis in after-grh/README.md.

- Literature (Opus, unverified): no single-modulus result above 2/3
  found, conditional or not; for zeta the record for simple zeros
  under RH alone is 19/27 (Bui-Heath-Brown).
- Conrey-Ghosh-Gonek in the family (Fable writer, hostile Fable
  reader): 19/27 stands as a prediction; 35-45 pages of proof remain;
  the lower limit on T in the writer's note was an artefact of its
  weights. The writer corrected my brief: "bandwidth capped at 1,
  hence 0.6725" does not follow under GRH, because positivity outside
  the band is then available.
- That correction gave the night's result (Fable writer, hostile Fable
  reader, Proposition 1 read by me, certificate script rerun by me):
  for q prime, under GRH for the characters mod q, the sum of
  multiplicities over the zeros with |gamma| <= T is at most
  (1.3207645 + C E) times their number, E = L log T/T +
  (log T + log L)/L, L = log(qT); so at least 0.679235 simple and
  0.839617 distinct. The reader found no gap and one false numerical
  bound (kappa <= 1.003874, corrected to 1.003875, not used in the
  proof); six minor findings are open. This is the first round in
  which the next reader found no error that mattered; that is a
  reason to have it read again before it goes anywhere, not a reason
  to trust it more.
- A finding about third-party code (the verification routine in the
  ancillary files of arXiv:1810.08843 judged not valid as written;
  constant confirmed by an exact certificate) stays inside after-grh/
  until their code has been run and Fredrik decides.
- Lean archive map (Opus, unverified, reading only).

Prior-art search for the family theorem is running; the result is not
called new until its verdict has been read against the sources.
Nothing was sent anywhere. Open decisions are listed in
after-grh/README.md, Section 5.

## 2026-11-23 07:35 — The 0.6792 note as a short paper (draft, not deposited)

Fredrik, 06:25: "Ja, gör 0,6792-noten till ett kort papper." Deposit
is a separate decision and waits for his word.

- after-grh/paper/grh-family-simple-zeros.tex (12 pages, PDF beside
  it): "Simple zeros of the Dirichlet L-functions to a prime modulus
  under the generalised Riemann hypothesis". Written by one Fable
  writer from after-grh/sdp-family-note.md, with MINOR 2-7 of the
  first verification applied. New against the note: the theorem and
  the corollary are stated for both windows, [-T, T] and (T, 2T]
  (Lemmas 4.2 and 4.5 and Proposition 4.6 written for an interval).
- Hostile Fable reading of the LaTeX text and the script
  (after-grh/paper/HOSTILE-READING.md): the theorem and the corollary
  stand for both windows; no error in the proofs; two errors outside
  them (a false sentence in Remark 1.4; three inaccurate statements
  about the search) and sixteen minor findings. The coordinator read
  the whole text and recomputed the error terms of the new part
  before the report came in, and found nothing more than wording.
- Corrections applied by the coordinator, then read by a separate
  Fable checker (after-grh/paper/CORRECTIONS-CHECK.md): 13 of 18
  hunks in order, 5 with a finding, none in a statement or proof. The
  checker's repairs were applied as proposed and read by the
  coordinator; nobody else has read those last repairs. This is the
  seventh round in a row in which a correction contained something
  the next reader found.
- Public script after-grh/paper/scripts/certificate.py: the working
  script without the block on the verification routine of the
  ancillary code of arXiv:1810.08843, with a SHA-256 check of the
  data file, hard assertions for every statement of Proposition 3.1,
  and a refusal to run under -O. The paper, the script and its log
  were searched by two readers for traces of that finding: none.
  WRITER-NOTES.md, HOSTILE-READING.md and CORRECTIONS-CHECK.md do
  name it and are internal; a deposit contains the tex, the PDF, the
  script and the log only.
- Prior-art recheck (one Opus agent, unchecked,
  after-grh/sdp-family-prior-art-recheck.md): still not found;
  listings read through the Monday 23 November mailing, which
  contains submissions to Friday 20 November 14:00 ET. Hua-Yang's two
  papers together give 0.6725 unconditionally on every range where
  the error of part (i) tends to zero, so the gain of the paper is
  the constant, under GRH, and part (ii). The paper says so.

Open: second prior-art recheck after the Tuesday 24 November mailing;
Fredrik reads the PDF and decides on deposit (where, and whether as a
record of its own). Nothing was sent anywhere.

## 2026-11-23 08:37 - External referee report on the short paper: prior art our searches missed, and a sharper error term

Fredrik relayed a three-page report prepared with OpenAI Codex
(external-review/grh-family-referee-report-codex-2026-11-23.pdf,
excluded from snapshots) with the instruction to be critical and to
take nothing in merely because it was proposed. Assessment point by
point: after-grh/paper/codex-referee-critique.md.

- Point 1, accepted, and a failure of ours. T. Z. Liu, "Pair
  correlation of L-zeros and Hooley's conjecture" (Hexagon
  2611.00509v1, 16 November 2026; pp. 1-8 read by the coordinator,
  the rest by one Opus searcher): for the characters of one prime
  modulus, at fixed height and with band-limited Schwartz weights,
  the form factor on |alpha| < 1 without hypothesis, and under GRH at
  least 2/3 - o_f(1) simple zeros. Our two prior-art searches had
  stated that no GRH result on simple zeros existed for this family.
  They covered arXiv, Zenodo, GitHub and citation indexes and never
  looked at this server. The Hexagon catalogue (1375 records since
  1 September 2026, 434 in number theory) was then searched
  (after-grh/sdp-family-prior-art-hexagon.md, unchecked): nothing
  else on this family. Liu's regime (fixed height, weights, 2/3) and
  ours (T/(log q log T) -> infinity, sharp windows, 0.6792) do not
  overlap; the theorem of the paper is still not found stated.
  Liu's Theorem 2 is unconditional and belongs in the prior-work
  section of the 2.6 draft and of the arXiv edition as well; nothing
  was changed there (Fredrik's decision).
- Point 2, accepted: the abstract states the inequality as the sum of
  m^2 against the sum of m over the distinct non-trivial zeros.
- Point 3, accepted after recomputation and extended. Proposition 2.1
  now takes the error on the band through its integral. Theorem 1.1:
  E_1 = L log T/T + log T/L (was + (log T + log L)/L), from the band
  beta = 1 - log T/L exactly; E_2 = L log T/T + 1/L (was + log L/L),
  from beta = 1. The report had the second; the first is ours.
- Point 4 (the Lean paragraph to a footnote): not applied; Fredrik's
  decision.
- All changes were read by a separate hostile Fable checker
  (after-grh/paper/REFEREE-CHANGES-CHECK.md, 24 hunks): the new
  Theorem 1.1 stands as printed; two findings of precision in the
  text and four nits, repaired as proposed and read by the
  coordinator only.

Lesson, also in the session memory: a search is as wide as the list
of places it looks; every search report names the servers searched,
and no sentence of the form "nobody has" may be wider than that list.
Not deposited; nothing was sent anywhere.

## 2026-11-23 10:01 - Second external reply (ChatGPT) on the revised short paper

Relayed by Fredrik; it reviews the PDF of commit 3eebc11. It accepts
the restated Proposition 2.1 and both new error terms after its own
recomputation, and asks for two corrections about Liu, both verified
at the source (Liu pp. 4, 18-19) and applied: Remark 1.3(d) no longer
writes the unconditional pair weight as f(gamma) conj f(gamma'), and
it now says that Liu's proof contains a weighted form of
N* <= (4/3 + o(1)) N. Our assessment and the Hexagon search record had
said that Liu has no multiplicity bound; corrected in both
(after-grh/paper/codex-referee-critique.md, addendum). The corrected
remark has been read by the coordinator only. Not deposited.

## 2026-11-23 11:18 - Two decisions by Fredrik; Liu's preprint in the prior-work section of the 2.6 draft

Fredrik asked for a for-and-against evaluation of the two points left
open by the referee round and decided as recommended.

1. The Lean paragraph of the short paper stays in the introduction,
   unchanged. At deposit time the status of the three checks that were
   still running at the 22 November stamp is read again; only if they
   have passed is a sentence added that the bounds hold without
   hypothesis granted the formal proof. The footnote variant is
   dropped: it would have to shorten the paragraph and lose its
   distinctions.
2. Liu's preprint (Hexagon 2611.00509v1) is recorded in Section
   "Relation to prior work" of latex/family-theorem.tex as a note
   dated 23 November 2026, with a bibliography entry; the review
   package has no such section. Statement level: the family, the
   fixed weight, Theorems 2 and 3 (both without hypothesis), the two
   GRH-conditional corollaries on simple zeros, Remark 2, that it
   cites neither Hua-Yang paper nor this deposit, and that fixed T
   lies in the range of Hua-Yang's Theorem 2.1 (re-read at the source,
   pp. 3-4: every T = Q^xi with xi > -1, Q = log q). Its proofs were
   not checked.

A separate reader (Opus) checked the note clause by clause against
both PDFs (external-review/liu-2611.00509-note-check.md): stands with
one correction, the paraphrase of Theorem 3 (B unbound, two "for
every" dropped); applied, together with "fixed" for "bounded" height.
The two changed sentences were read by the coordinator only. Build 53
pages; consistency checker PASS. Also recorded: the recommendation of
an arXiv submission in the second external reply answered a framing
Fredrik gave that reviewer and is not a plan.

## 2026-11-23 11:40 - Short paper: cold end-to-end read before a deposit; seven findings assessed

Fredrik asked whether the short paper is ready to deposit. Answer: not
before (a) a cold read of the final text, (b) the recheck after the
Tuesday arXiv mailing, Hexagon included, (c) the Lean status read
again; PLAN.md has the box.

(a) is done. A fresh hostile reader (Fable), kept from the earlier
reports, read the whole text, redid the computations, ran the
certificate (output identical to the log) and compared the claims
about other papers with their sources: no error; every numbered
statement proved as stated; seven imprecisions and a list of nits
(after-grh/paper/FINAL-READ.md). Six imprecisions applied after
checking each (the search sentence; Hua-Yang at fixed height in
Remark 1.3(d); the word "proof" for the Lean release; two missing
steps in Remark 1.3(a); "according to its report" in Section 6;
Lemma 10 of Chirre-Goncalves-de Laat), one rejected against the
search record (the date of the search), the nits applied selectively;
the assessment is at the end of that file. The round's changes have
been read by the coordinator only and go to a separate reader with
the changes of (b) and (c). The paper is now 13 pages. Not deposited.

## 2026-11-23 13:26 - Short paper: supplementary external source review assessed

Fredrik relayed a second report by OpenAI Codex on the short paper
(two pages; external-review/grh-family-source-review-codex-2026-11-23.pdf,
export-ignored). It read the PDF of commit 12044e5, reports no error,
checks four sources and confirms the six changes made after the cold
read. Each claim was checked before anything was changed; the
assessment is the last addendum of
after-grh/paper/codex-referee-critique.md.

- The coordinator had told Fredrik that "Pratt, Theorem 1.1" was an
  unchecked source of the short paper. Wrong: [P] there is the
  project's own deposit (its statement in Remark 1.3(c) agrees with
  Theorem 1.1 of the main paper). The review found, correctly, that
  the short paper does not cite Pratt, and that Pratt's 50.073%
  (arXiv:1804.01445) carries an error notice since September 2024,
  confirmed by Cech-Matomaki, arXiv:2501.12526, p. 5. Both read.
  literature-fixed-modulus.md already warned; the November literature
  notes and the DPR reading note presented the figure as established
  and now carry a status note. No paper text cites it.
- Montgomery 1973 read at pp. 181-182 from the author's posted scan:
  the review's description holds. Section 6 of the short paper no
  longer lists it as not read.
- The search sentence of Section 6 says "under GRH" again, as the
  search record frames the question, and keeps the clause on the
  unconditional results.
- Unchanged: Goldston-Gonek-Ozluk-Snyder and Ozluk 1996 stay listed as
  not read (the review read abstracts only).

Build: 13 pages, no TeX error, prose lint clean; PDF SHA-256 begins
ded288eaa889. The three changed sentences have been read by the
coordinator only. Not deposited.

## 2026-11-23 13:50 - Short paper: Fredrik decides to deposit today; Lean status, recheck, separate read of all changes

Fredrik decided to deposit the short paper today instead of waiting
for the Tuesday arXiv mailing: an earlier date is the protection
against being anticipated, and the paper already states that
submissions after the cutoff of 20 November were not searched. The
recheck after that mailing becomes a step after the deposit.

- Lean status (the decision rule of 23 November): Sutherland's page
  is unchanged since 22 November 16:20 UTC and three checks are still
  running. No sentence added.
- Hexagon rechecked through its API at 13:34 CET: newest record still
  2611.00829 of 21 November. arXiv announces nothing new before the
  night.
- A separate reader (Fable) read all changes since the cold read
  against the sources (after-grh/paper/DIFF-READ.md): no false
  mathematical statement; one error, the sentence "we have found no
  human-readable account of the argument", which our own search
  record of 23 November contradicts (four expositions on Hexagon);
  five imprecisions (the issuers of the joint statement; the end of
  the Method paragraph; the constant C_3, undefined and used in two
  places where the stated reason did not suffice, now C_0 + 2; the
  sentence on F >= 0 in Remark 1.4; what was read of Montgomery 1973).
  Each checked and applied; the same reader checked the corrections
  and asked for one more clause and three small points, applied and
  read by the coordinator only.
- The corrected sentence is in the Lean paragraph that Fredrik had
  decided to keep unchanged; he has been told.
- Draft of the Zenodo record: after-grh/paper/zenodo-description.md
  (a record of its own; preprint, CC BY 4.0; four files).

Build: 13 pages, no TeX error, prose lint clean; PDF SHA-256 begins
1cd027ae9d4b. Not deposited yet: Zenodo needs Fredrik's login and his
click on Publish.

## 2026-11-23 13:55 - Short paper: Zenodo draft 24465531 filled and saved, not published

A new record (not a version of the main record), draft 24465531,
filled in Chrome after Fredrik logged in, as in
after-grh/paper/zenodo-description.md: preprint; title of the paper;
Prüzelius, Fredrik with ORCID; publication date 2026-11-23;
version 1; CC BY 4.0 (the form's default); five keywords; the
description in four paragraphs; related works (cites arXiv:1810.08843,
arXiv:2608.16034, arXiv:2609.27808 and 10.5281/zenodo.24264790). Four
files uploaded through the form; Zenodo's md5 values equal the local
ones (PDF b1ed9c1d..., tex 55fbf35e..., certificate.py fc216404...,
certificate.log 2de02f27...), which are the files of commit b411149.
The draft read back from Zenodo's API agrees field by field.

Two slips while filling, both corrected before the last save: the
editor turned the two asterisks of "N*" into italics (the paragraph
was retyped with the asterisk operator), and a click on the open
subject list added an unrelated MeSH subject (removed; the read-back
shows the five keywords only).

STAGING FREEZE: the four files are not touched until Fredrik has
published or decided otherwise. Remaining, Fredrik's: read the
preview, click Publish. After publication: record the DOI here and in
after-grh/README.md, and run the prior-art recheck after the Tuesday
24 November arXiv mailing.

## 2026-11-23 14:26 - Short paper: title changed before the deposit; draft 24465531 updated

Fredrik raised the title; an external reply (ChatGPT, relayed by him)
proposed naming the family, since "Simple zeros of the Dirichlet
L-functions to a prime modulus ..." can be read as a statement about
each L-function. The coordinator had named the same weakness and at
first advised leaving the title; that advice weighed ten minutes of
work too heavily and was withdrawn. The reply's own wording was not
taken because its frame ("Simple zeros in a prime-modulus ... family")
is that of the title of arXiv:2608.16034. Fredrik chose: "Simple zeros
in the family of Dirichlet L-functions to a prime modulus under GRH".
The running head is unchanged.

Changed: the title line of the tex; rebuilt (13 pages, no TeX error,
no unresolved reference); the PDF and the tex replaced in the Zenodo
draft and the title field changed; a DOI reserved for the draft
(10.5281/zenodo.24465531; registered on publication). Read back from
Zenodo's API: title, version 1, five keywords, four related works,
four files with md5 equal to the local ones (PDF f7922647...,
tex 196f536d...); status draft, not published. PDF SHA-256
91f379fbe4710a3eeda13cca643b153f13aa4ac3d7cee41782ecec3995dc5014.

STAGING FREEZE continues. Remaining, Fredrik's: click Publish.

## 2026-11-23 14:36 - Short paper published on Zenodo: doi:10.5281/zenodo.24465531

Fredrik clicked Publish. Read from Zenodo's public API at 14:36 CET:
status published; record created 2026-11-23 13:35:33 UTC;
doi:10.5281/zenodo.24465531 (concept DOI 10.5281/zenodo.24465530);
title "Simple zeros in the family of Dirichlet L-functions to a prime
modulus under GRH"; version 1; preprint; CC BY 4.0; creator
Prüzelius, Fredrik with ORCID; five keywords; four related works; four
files whose md5 values equal the local files of commit df90137
(PDF f7922647..., tex 196f536d..., certificate.py fc216404...,
certificate.log 2de02f27...). https://doi.org/10.5281/zenodo.24465531
resolves to the record.

What the record does not have, stated in the paper itself: a human
reader; the constant C; the arXiv submissions made after 14:00 ET on
20 November. The recheck after the Tuesday mailing is the first box
of the new PLAN item. The staging freeze is lifted; the deposited
files are fixed at commit df90137, and any change to them is a
version 2.


## 2026-11-23 23:12 - Evening status read after the deposit (Hexagon, Lean status, mail)

At Fredrik's question whether anything new had happened. Read at
23:10 CET; nothing was changed in the deposited files.

Hexagon (hexagonmath.org, API works?limit=100, three pages, the 300
newest records by sort date): catalogue 1488 records (1375 at 13:34
CET); 112 new identifiers, 2611.00831 to 2611.00948, all published 23
November between 15:25 and 22:10 UTC. Titles of all of them and the
abstracts of the number-theory ones were scanned for a multiplicity
bound or a proportion of simple or distinct zeros in the family of
Dirichlet characters to a prime modulus: none. Related to the Lean
release, by title and abstract only, none read: 2611.00832
(M. O. Rubinstein, the argument for the Riemann zeta function, 265
pages, stated to be work in progress), 2611.00833 (an Arakelov-theoretic
description), 2611.00839 (auxiliary primes and interpolation points in
the argument for Dirichlet characters), 2611.00881 (a static audit of
the archive). Results conditional on RH posted the same day:
2611.00885 (Goldbach numbers in intervals of length 2 log^2 x).

Not searched in this read: arXiv (the Tuesday mailing appears about
02:00 CET on 24 November; that recheck is box (a) of the PLAN item
"After the deposit of the short paper" and is still open), Zenodo,
GitHub, MathSciNet, zbMATH, Google Scholar, viXra.

Lean status. Sutherland's page (https://math.mit.edu/~drew/grh/), last
updated 2026-11-23 14:35 UTC, after our read of 13:33 CET: Lean's
default kernel accepts the full export (exit 0 at 18:44 UTC on 22
November); the unmodified Comparator v4.33.0 passes end to end (exit 0
at 09:10 UTC on 23 November); the paranoid kernel accepts the export
with one allocator setting changed. Still running according to the
page: the paranoid kernel with default settings and the lake
comparator (v4.36.0) run. The joint statement of the Lean FRO and the
Mathlib Initiative is byte-identical to the copy of 13:33 CET.
Alpoge's note (alpo.ge/remark.pdf) is byte-identical to the copy of 20 November. Fredrik's rule (no
sentence that drops the hypothesis until those runs are done) is
therefore still not met; the short paper is unaffected, its sentence
on Sutherland's page describes the page as read on 20-23 November.

Mail. A reply on the letter of 18 November about arXiv:2505.18712 came
on 21 November and had not been recorded. The readings stay export-ignored; whether they leave
export-ignore is Fredrik's decision (PLAN box updated). No mail from
Johns, Liu, Hua or Yang. Zenodo record 24465531: revision unchanged,
statistics not yet counted.

## 2026-11-23 23:36 - Reply to Sodergren drafted (not sent)

On Fredrik's yes. A short reply to the answer of 21 November: thanks,
and one paragraph that points to the short paper with its DOI; no
request, no endorsement matter. Recorded in
`letters/sodergren-lemma22-thanks.md`; Gmail draft
r1157172689809258156, threaded in the conversation. Fredrik reads and
sends.

## 2026-11-24 00:01 - Reply to Sodergren sent

Fredrik sent the reply on 23 November at 23:38 CET, unchanged from the
draft (read back from the sent message). In the plain-text part that
Gmail generated on sending, the superscript of (log q)^A is lost; the
HTML part is correct. `letters/sodergren-lemma22-thanks.md` and the
PLAN box updated.

## 2026-11-24 08:46 - Prior-art recheck after the Tuesday mailing: not found

Box (a) of "After the deposit of the short paper". arXiv (the Tuesday
mailing through the API, since the listing page was a cached copy of
Monday's: 71 math.NT entries submitted 20 November 19:00 UTC to 23
November 18:56 UTC, and eight keyword queries over all categories),
Hexagon (7 new records, 1495 in all), Zenodo (three queries) and
GitHub (repository search). Verdict NOT FOUND, unchanged. Close items,
none of them the statement, are listed in
`after-grh/prior-art-recheck-2026-11-24.md`, among them a Lean
statement on the zeros of xi' under RH (Zenodo 24454639). Not
searched: MathSciNet, zbMATH, Google Scholar, viXra; GitHub code
search. Open: the Wednesday mailing.

Lean status at 03:30 UTC (Sutherland's page): the paranoid kernel
accepts the export with default settings; the last stage of the lake
comparator run (Lean's default kernel) is the one run still open.
Zenodo record 24465531: 2 views, 5 downloads. No mail on the paper.

## 2026-11-24 13:07 - Letters to Liu and to Hua and Yang about the short paper drafted (not sent)

Fredrik, this morning: yes to both drafts. Two new messages in his
Drafts folder, each three sentences and the DOI: to T. Z. Liu (the
address printed in Hexagon 2611.00509v1) and to Yang with Hua in copy
(the addresses of the August letters). Each states the result of
Theorem 1.1(ii) and Corollary 1.2 for T >= (log q)^A, names the
ingredients of the proof, and points to the part of Remark 1.3 that
describes the recipient's work, asking for a correction if it
misstates anything. Nothing else is in them. Checked before writing:
arXiv:2608.16034 still at v2, arXiv:2609.27808 at v1, Hexagon
2611.00509 at v1 (09:32 UTC). Texts and what rests on what:
letters/liu-short-paper.md, letters/hua-yang-short-paper.md. The
letters were read against Fredrik's nine rules by the coordinator
only; no separate reader. Not sent; Fredrik sends.

## 2026-11-25 12:41 - Letters to Liu and to Hua and Yang sent; recheck after the Wednesday mailing: not found

Fredrik sent both letters on 24 November at 13:11 CET (seen in the
Sent folder; texts unchanged). No reply yet.

Recheck after the Wednesday arXiv mailing, with Hexagon, Zenodo and
GitHub: after-grh/prior-art-recheck-2026-11-25.md. Verdict NOT FOUND.
arXiv: 47 math.NT entries of the mailing and ten keyword queries.
Hexagon: 65 new records (1560). Close items, none the statement:
arXiv:2611.31915 (Zimeng Ye: a new proof of the Montgomery-Taylor
constant for zeta or one fixed Dirichlet L-function, unconditional;
literature of the main paper, not read); Hexagon 2611.01021 (form
factor above 1/2 just beyond alpha = 1, zeta under RH); Zenodo
24523203 (Iizumi, version 1.1.0: the conditional Lean statement on the
zeros of xi' now without hypothesis, by applying it to the theorem of
the compiled Lean release).

Lean release: Sutherland's page unchanged since 24 November 05:25
UTC; the last stage of the lake comparator run is still the one open
run (started 23 November 21:31 UTC; the same check alone took 48
hours). Joint statement and Alpoge's note unchanged. Zenodo record of
the short paper: 8 views, 10 downloads.

A page fetched during the news read (Scientific American) carries a
line addressed to language models with a link to "additional
instructions"; it was not followed.

## 2026-11-26 09:54 - Status read: all Lean checks finished; a shorter Lean proof; arXiv:2611.34546 claims 0.7127 for zeta under RH

On Fredrik's request for a status. Record:
after-grh/prior-art-recheck-2026-11-26.md. Verdict for the statement
of the short paper: NOT FOUND, unchanged (arXiv Thursday mailing, 32
math.NT entries; Hexagon, 51 new of 1611; Zenodo; GitHub).

Lean release: Sutherland's page (updated 25 November 22:05 UTC) says
all checks have finished; the lake comparator run ended with exit 0
at 21:49 UTC on 25 November. Fredrik's condition for a sentence
without the hypothesis is met; the decision is his.

A shorter Lean proof (github.com/lsernau/grh-lean, 25 November; about
300,000 and about 76,000 lines) has its own page of checks, all
finished and passed; its README says no mathematician has read it and
no paper comes with it.

arXiv:2611.34546 (Yuanda Xu): under RH, 0.7127 simple and 0.8537
distinct zeros of zeta, above 19/27 and 0.8477; Proposition 3 treats
the weighted family of Chandee-Lee-Liu-Radziwill (0.93509), not the
family to one prime modulus; it cites neither our papers nor Hua-Yang
nor Liu. Read: abstract, Section 1, Sections 7.2-7.3 and 8.2-8.3,
references; proofs not read. It bears on the box of 22/11 (a
Conrey-Ghosh-Gonek argument in the family): 19/27 is no longer the
figure to compare with.

Mail: no reply from Liu, Hua, Yang or Johns. Zenodo record of the
short paper: 8 views, 13 downloads.

## 2026-11-28 23:59 - Proposal: wording for GRH(q) in a version 2 of the short paper

On Fredrik's request. Sutherland's two pages (updated 27 November
17:27 UTC): all checks finished, nothing rejected; Alpoge's note and
the joint statement unchanged. Mathlib's DirichletCharacter.LFunction
read in the local copy (definition, LFunction_eq_LSeries,
differentiable_LFunction): the release's LFunction_eq_zero_re with
N = q is GRH(q) word for word. Proposal in
after-grh/paper/v2-hypothesis-wording.md: keep the theorem, the
corollary and the title conditional; add one sentence to the
abstract; rewrite the Lean paragraph of Section 1 to state that with
the Lean theorem the bounds hold for every prime q >= 3, with the
dependence; adjust Remark 1.3(c), Section 6, the bibliography and the
Zenodo record. Not read by a separate instance; deposited files
unchanged.

## 2026-11-29 19:17 - Status read: written accounts of the proof of RH and GRH posted on Hexagon; v2 wording amended

On Fredrik's request. Record: after-grh/prior-art-recheck-2026-11-29.md.
Statement of the short paper: NOT FOUND (Hexagon, 226 new records; no
arXiv mailing since 26 November). New: Hexagon 2611.01218 and
2611.01134 (698 and 604 pages, submitted under the name Baiying Liu,
Purdue) and 2611.01236 (Vincent Liu, 496 pages): written accounts of
the proof of GRH for Dirichlet L-functions and of RH; not refereed,
not read. The proposal after-grh/paper/v2-hypothesis-wording.md said
that no account in prose exists; amended. Hexagon 2611.01245: F(alpha)
> 1/2 up to alpha = 1.0000446 under RH (Remark 5.1 territory), not
read. Lean pages, Alpoge's note and joint statement unchanged. No mail
from Liu, Hua, Yang or Johns. Zenodo: 9 views, 15 downloads.

## 2026-11-29 19:27 - v2 wording rewritten: theorem without GRH(q), dependence stated beside it

Fredrik chose (29 November) the form with the hypothesis out of
Theorem 1.1 and out of the title, the dependence on the Lean theorem
LFunction_eq_zero_re stated in the abstract, in the paragraph before
Remark 1.3 and at the start of the proof. The proof sections keep
"Assume GRH(q)". after-grh/paper/v2-hypothesis-wording.md rewritten
(ten edits, ledger for the deleted paragraph); the earlier
conditional form is superseded. Not read by a separate instance;
deposited files unchanged; a version 2 waits for Fredrik's word.

## 2026-11-29 23:24 - Version 2 of the short paper: separate reader with Opus (Fable unavailable)

The hostile reader (Fable) stopped at once: the weekly Fable limit is
reached. With Fredrik's yes the reading runs with Opus instead, a
deviation from the subagent rule (Fable for hostile verification),
accepted because the task is mainly checking facts against primary
sources and consistency, not new mathematics. Report:
after-grh/paper/V2-READ.md.

## 2026-11-29 23:37 - Version 2 of the short paper: corrections checked; package for the ChatGPT review

V2-READ.md (Opus): one error (the sentence "everything else is proved
below"), twelve smaller points; all accepted after checking and
applied (75925f2). V2-CORRECTIONS-CHECK.md (Opus): no error, six small
points, applied (a7c9481). Assessment: after-grh/paper/V2-READ-ASSESSMENT.md.
Package for Fredrik to give ChatGPT, in ~/Downloads/chatgpt-review-short-v2/
(outside the repository): the v2 PDF built from a7c9481, the deposited
v1 PDF, the complete diff, and the prompt, archived as
external-review/openai-review-prompt-short-v2.md (four tasks: logical
status, facts about the Lean theorem, comparison with Hua-Yang,
regression; no verdict of ours stated). Nothing deposited.

## 2026-11-29 23:56 - External review (ChatGPT) of version 2 assessed: no error, five small findings applied

Review relayed by Fredrik: external-review/openai-review-short-v2-2026-11-29.md.
No error in the change of status; recommends keeping Theorem 1.1
without the hypothesis; confirms the Lean statement, the Mathlib
identification, the checks, the written accounts and the comparison
with Hua and Yang. Five findings (two imprecisions, three style), all
accepted after checking, applied; assessment in
after-grh/paper/openai-critique-short-v2.md. Not read again by a
further instance. Next: Zenodo description v2, rebuilt files, form in
Chrome; Fredrik clicks Publish; date line to equal the deposit date.

## 2026-11-30 00:05 - Zenodo draft of version 2 filled (24665041); STAGING FREEZE; Fredrik publishes

New version of record 24465531, draft 24665041, filled in Chrome:
title without "under GRH", publication date 2026-11-30, version 2,
description as in after-grh/paper/zenodo-description.md (version 2
section; the script L written as L, as in version 1), two related
works added (Sutherland's page, url, other; github.com/lsernau/grh-lean,
url, software). Files uploaded: grh-family-simple-zeros.pdf (md5
fe511701...), grh-family-simple-zeros.tex (85343929..., commit
ca44271 plus nothing), certificate.py (fc216404...), certificate.log
(2de02f27...), the last two unchanged from version 1. Draft read back
through the API: all fields as intended; creator, licence, keywords,
resource type unchanged from version 1. Decision kept: "Working paper"
stays (Fredrik). STAGING FREEZE: no further change to the paper files
before publication. Not yet published.

## 2026-11-30 00:06 - Version 2 of the short paper published

Fredrik published version 2 on 30 November 2026 (Zenodo created
2026-11-29T23:06:36 UTC): doi:10.5281/zenodo.24665041, concept DOI
10.5281/zenodo.24465530 unchanged; version 1 (24465531) is no longer
the latest. Read back through the public API: title, publication
date 2026-11-30, version 2, description of 2551 characters, the four
files with the checksums of the draft (PDF fe511701, tex 85343929,
certificate.py fc216404, certificate.log 2de02f27). The deposited
files are those of commit ca44271 (the PDF built from it). Any further
change is a version 3.

## 2026-12-03 14:12 - Status read; GRH beyond Q claimed; Kim's EP1 bound checked

On Fredrik's request for a status, and his yes to both follow-ups. after-grh/prior-art-recheck-2026-12-03.md: verdict for
the short paper NOT FOUND, unchanged; arXiv math.NT past week (297),
Hexagon newest 100, Zenodo, GitHub, web and mail searched. New claims
of RH for Dedekind zeta of totally real and CM fields: Axiom Math,
Hexagon 2611.01389 with the Lean repository AxiomMath/erh-totally-real
(three published theorems enter as axioms), and B. Liu,
arXiv:2612.00545; the chat answer of 30 November said no such claim
existed and is corrected in that file. Close item: C. Kim, Hexagon
2612.00309 (Zenodo 24779863), the CGdL test function applied to one
linear combination of Dirichlet L-functions, 67.92%; does not cite
our papers. Its unconditional bound 1.3200964896831 <= C_1 for the
EP1 problem is the same problem as Proposition 3.1 of the short paper
with beta = 1, so that route cannot give more than 0.6799035 simple /
0.8399518 distinct (ours 0.679235 / 0.839617). Both dual certificates
checked by after-grh/scripts/kim_dual_check.py (own code, data files
only, margins about 1e-6, exact c_0 as stated); the duality argument
read and found sound; the approximation corollary read only. Note:
after-grh/kim-ep1-ceiling.md. Not a hostile Fable verification;
nothing changed in the papers.

## 2026-12-03 22:43 - Further analysis: Kim's bound verified; a possible route past the ceiling

On Fredrik's request for more material for the two decisions, three
agents. (1) Hostile Fable reader, after-grh/kim-ep1-hostile-check.md:
Kim's C_1 >= 1.3200964896831 HOLDS (convention identical to
Carneiro-Milinovich-Ramos arXiv:2310.01913; duality proof; both
certificates in rigorous interval arithmetic, margins about 1e-6;
the approximation corollary; the mapping Z(f) = C(h)/h(0) to
Proposition 3.1 for every beta <= 1). No earlier non-trivial lower
bound found (only C_1 >= 1). (2) Opus,
after-grh/ep1-literature-and-family-support.md, unchecked: Kim's
bound is new; Goldston-Yildirim (Canad. J. Math. 50 (1998), Thm 4)
gives under GRH a lower bound for a variance in progressions mod q
which, translated by the agent, is the family input F >= 3/2 - alpha
on 1 <= alpha <= 3/2 - delta that Remark rem:1.3155 calls missing; a
transfer lemma, the GRH used and uniformity at polylog height remain
to be checked. If it holds, the 1.3155 functional gives 0.6845 /
0.84225. (3) Opus, after-grh/grh-totally-real-cm-status.md,
unchecked: scope and reception of the Axiom and Liu claims (one
independent build; no expert statement; DKSW accepted in Duke);
de Laat-Rolen-Tripp-Wagner need only RH for zeta_K, K abelian, hence
are unconditional by the Dirichlet theorem; no natural analogue of
the short paper over totally real or CM fields found. Nothing changed
in the papers.

## 2026-12-04 00:25 - Goldston-Yildirim route: hostile check, the transfer fails

On Fredrik's word, a hostile Fable reader checked the route proposed in
after-grh/ep1-literature-and-family-support.md (B1):
after-grh/gy-route-hostile-check.md. Goldston-Yildirim, Canad. J. Math.
50 (1998), Theorem 4, is transcribed correctly, and with h = x/T,
x = (qT)^alpha its main term is exactly (3/2 - alpha)L. But its
statistic is, by Plancherel, a sinc^2-weighted mean square of the
character sums over all heights (31 percent of the kernel mass in
|t| <= T); passing to M_I(x) on the window needs an upper bound for
sum_chi |A_chi|^2 at heights T < t < x/q that is not available (the
missing information is F << 1 beyond alpha = 1). GY use RH and GRH for
moduli up to (qx/h)^(1/2), not GRH(q). Verdict: no new theorem; the
input of Remark rem:1.3155 is not in print. Evaluating CGdL's tilde-Z
on their tildeZ-40.txt (60-digit Decimal, not exact) gives
1.3154292410, i.e. 0.684570 / 0.842285, which a family analogue of
GGOS would give under RH + GRH for moduli up to (qT)^(1/2), for
q -> infinity and log T = o(q). Correction note added to B1 of the
literature report. Nothing changed in the papers.

## 2026-12-04 09:23 — version 3 of the short paper prepared (not released)

On Fredrik's word (4 Dec). Two additions to
after-grh/paper/grh-family-simple-zeros.tex: (1) a closing paragraph
of Remark rem:known: the forms of RH assumed in items (a), (b), (d),
in CGdL and in dLRTW concern zeta and Dirichlet L-functions and hold
by the Lean theorem (dLRTW's GRH read at the source, arXiv:1908.04876v1:
the zeros of zeta_K on the line; zeta_K a product of Dirichlet
L-functions for abelian K; modulus 1 is RH via Mathlib
LFunction_modOne_eq). The "under GRH" phrases stay as the authors'
hypotheses. CKLL (degree two) is not mentioned: its text could not be
read. (2) a closing paragraph of Remark rem:1.3155: by Kim's
Corollary A.2 (lower bound for the CMR constant C_1), Proposition 3.1
gives no constant below 1.3200964 for any f and beta; c_0 exceeds
Kim's bound by less than 6.7e-4. Also: \date (version 3, 4 December
2026), one provenance sentence, bibitems CMR (Math. Comp. 94 (2025),
checked via Crossref) and Kim (Zenodo 24779863, Hexagon 2612.00309v1).
Hostile Fable reader: after-grh/paper/V3-READ.md, all edits HOLD,
small wording corrections applied; a second Fable instance checked
the corrections (appended there): HOLD. tectonic clean, prose_lint
clean. PDF md5 03f87c118f5a44cbbdc0972d35d0d5b1. Zenodo description
for version 3 drafted (after-grh/paper/zenodo-description.md).
Open: Fredrik's choice of version label (3 or 2.1); then the Zenodo
form, and Fredrik clicks Publish. The \date must be the release day.

## 2026-12-05 11:36 — beyond-ceiling scouting (Opus, unverified)

On Fredrik's invitation to propose investigations (5 Dec). News check:
no mail on the papers; arXiv math.NT and Hexagon: nothing on simple
zeros in Dirichlet families. Opus scout:
after-grh/beyond-ceiling-scouting.md (unverified candidate). Xu
(arXiv:2611.34546v2) read in full; his second-order certificate
recomputed exactly (276640/392159; Thm 4.5 value 0.70736457689990).
Combined with the CGG-family route (cgg-family-feasibility.md) at
mollifier length q^theta, Xu's witness gives a lower bound beating
0.679235 from theta >= 0.3778, Kim's ceiling from theta >= 0.3858,
19/27 from theta >= 0.4909; endpoint 0.70736 (EXPECTED). New on
Zenodo: Devine 24769703 (3 Dec), 0.71500825 simple for zeta under RH,
Lean-checked certificates. Note on the scout's open item: the extra
GRH for primitive characters of conductor up to (qT)^(1/2) is covered
by the Lean theorem LFunction_eq_zero_re, which holds for every
modulus. Nothing in the papers changed.

## 2026-12-05 23:57 — G2(c) of the CGG family route: candidate proof (Fable)

On Fredrik's word (5 Dec: run the cheap falsifiers). after-grh/g2c-mollifier-partial-sums.md (Fable, candidate until an
independent hostile check): under GRH for every Dirichlet character
(the Lean theorem) the mollifier partial sums B(s,psi,d,e) are
<< kappa(de)(K(|t|+3))^eps on Re s >= 1/2+eps, uniformly in y, and
the twisted series A_nu are holomorphic and << (dK|s|)^(4eps) there;
the resulting count gives error << y^(1+eps) q^(1/2+eps), o(q) for
every theta < 1/2. No loss of theta. Remaining GAP: the kernel Mellin
bound (H_W) = step G2(a). The other falsifier (hostile check of Xu's
Thm 5.1) is still running. Publication of version 3 of the short
paper on hold for the ChatGPT review (memo c996f6f).

## 2026-12-05 23:58 — Xu's Theorem 5.1: hostile check HOLDS (Fable)

after-grh/xu-thm51-hostile-check.md: Xu, arXiv:2611.34546v2,
Theorem 5.1 HOLDS for d = 1 under GRH and under RH. Steps 3-7
re-derived; d = 1 compared with Benli-Elma-Ng arXiv:2311.13554
(agree on the overlap; two misprints in BEN (27) confirmed);
numerical check with own Riemann-Siegel zeros up to T = 3*10^4
(agreement 0.1-1 percent); Theorem 4.5 constant 0.70736457689991
recomputed exactly. Two minor gaps outside Theorem 5.1's own argument
(uniformity claims about BEN and Bui-Heath-Brown). The cheapest
falsifier of the beyond-ceiling route did not fire; the risk is in the
family analogue (G1-G4 and the family mixed moment).

## 2026-12-06 00:14 — G2(c): independent hostile check HOLDS (Fable)

after-grh/g2c-hostile-check.md: the candidate proof in
after-grh/g2c-mollifier-partial-sums.md HOLDS (Lemmas 3.1-3.7, Lemma
4, Theorems 1-2, the count of Corollary 3 recomputed; the twist by
psi-bar(+-q) and the condition (N,q)=1 checked numerically end to
end, 792 cases). Every theta < 1/2 survives, conditional on the
kernel hypothesis (H_W) = G2(a), which stays open. Minor findings:
a false intermediate inequality in Lemma 3.5 (conclusion true),
Theorem 2's exponent 5 eps for nu = 2, a weaker-than-true constant in
Section 7. None affects a statement.

## 2026-12-06 01:11 — family mixed moment: main term agrees with Xu (Fable, candidate)

after-grh/family-mixed-moment-main-term.md (Fable, candidate until an
independent hostile check; the first run hit the output limit and was
resumed): the principal part of the family mixed moment with Xu's
witness equals Xu's density D_1 under the dictionary T <-> qT, term
by term; the conductor cancels at the saddle; the dictionary is
forced. Constant unchanged: 0.70736457689990 at theta -> 1/2. Own
numerics with zeros of L(s,chi) for q = 5, 7, 11, 13 (1477-1789 zeros
each): agreement 0.1-1 percent at q = 11, 13; the deficit at small q
is the predicted -1/(q-1)^2. Two places where the family proof must
differ from a literal port of Xu (exact kernel W_- instead of
pointwise stationary phase; prime sum inside the Mellin integral).
Weakest point: the kernel bound (H_W) = G2(a), on which the error
terms depend, not the main term.

## 2026-12-06 01:41 — family mixed moment: hostile check HOLDS WITH GAPS (Fable)

after-grh/family-mixed-moment-hostile-check.md: the main-term identity
(conductor cancels at the saddle; orthogonality, 1/q line,
Ramanujan-sum principal parts, residues = Xu's D_1 under T <-> qT)
re-derived independently and HOLDS; own zero finder and contour
residues for q = 11, 13 reproduce the numbers, and five alternative
formulas are rejected by them. Gaps, all in the error analysis at
polylogarithmic T: (1) the Stirling sketch of (H_W) omits
e^{pi t/2}; in absolute value there is no decay of the Mellin
transform of W_- for t > 0, so (H_W) is open and the contour shift of
Section 4.2 depends on it too; (2) the W(gamma/T) -> W_T step needs a
mean-square bound or a theorem stated for W_T; (3) right-line
off-diagonal: argument wrong, conclusion right. Lesson: every
"T^{-B} times the trivial bound" step of Xu fails at polylog T. The
finding (1) was passed to the G2(a) agent, still running.

## 2026-12-06 01:46 — G2(a): kernel Mellin bound proved (Fable, candidate)

after-grh/g2a-kernel-mellin-bound.md (candidate until an independent
hostile check): (H_W) is true as stated, for the note's flat windows
and for Xu's weight, both signs: |W-hat(x+it)| <= K (1+|t|)^{-2} on
1/2 <= x <= 3/2 with K <= 4.1e7 ||Phi||_inf T_2^4 for sigma >= 1
(Theorem 6.1), independent of T_1 and q. The decay comes from the real
representation W_+(r) = int e(r(1-e^{-u})) H(u) du and three
integrations by parts in u; the Barnes representation alone has
exponent 0 on one side (the objection of the mixed-moment hostile
check, found independently). The Barnes formula (3.4) of the
mixed-moment note is now proved. Numerics: bound holds everywhere,
cancellation on the zero-exponent side confirmed. sigma must be >= a
constant to avoid a q-power loss. Not treated: the 1/q line, the
kernel bounds for G3.

## 2026-12-06 02:03 — G2(a): independent hostile check HOLDS WITH GAPS (Fable)

after-grh/g2a-hostile-check.md: Theorem 6.1 of
after-grh/g2a-kernel-mellin-bound.md HOLDS; every lemma re-derived;
own numerics with the kernel computed from its definition and the
Mellin transform by direct quadrature (5 windows, both signs) agree.
Gaps, none affecting theta < 1/2: (G1) the mixed-moment note's 5.2
bounds the prime sum by L^C (1+|s|), so it needs (1+|t|)^{-3}, not
(1+|t|)^{-2} (repair: prime sum << L^C min(1+|t|, y^{1/2}), or
Theorem 6.1 with one more integration by parts); (G2) inversion proved
on the strip only (only x = 3/2 is used); (G3) a citation wording.
New: e^{25/(4 sigma^2)} in K is forced by the statement itself, so
sigma >= 1 is required, not a convenience.

## 2026-12-06 07:06 — Beyond the ceiling: two papers; G1, G3, G4 launched

Fredrik chose the two-step route: paper 1 is the Conrey-Ghosh-Gonek
argument in the prime-modulus family alone (19/27 - o(1), every
theta < 1/2, under GRH, which holds by the Lean theorem); paper 2 adds
Xu's local test (0.7074) and owns the three error-term repairs of the
family mixed moment. Three Fable agents launched for the gaps of
paper 1: G1 with the weighted zero count and the passage to the sharp
count (the fifth gap of cgg-family-verification.md) and the second
line of (2.2) (after-grh/g1-residues-and-zero-count.md); G3, the
principal-character main term, including the kernel log-moment
question (after-grh/g3-principal-main-term.md); G4, the continuous
moments derived from the family twisted second moment without
Conrey 1983 (after-grh/g4-continuous-moments.md). Each is a candidate
until an independent hostile Fable check.

## 2026-12-06 07:42 — G4 candidate written; hostile check launched

after-grh/g4-continuous-moments.md (Fable, candidate; commit 453e19d):
the continuous moments of paper 1 from a family twisted second moment
with shifts, derived from the approximate functional equation,
orthogonality by parity and Lemma G of the feasibility note, without
Conrey 1983; RH for zeta only, in the mollifier sum. Constants
-(1 + theta^{-1} int P'^2) and 3(1/2 + theta int P^2 + (3 theta)^{-1}
int P'^2) with main-term factor (q-1); polynomial identities checked in
rational arithmetic (after-grh/scripts/g4/). An independent hostile
Fable check is running (after-grh/g4-hostile-check.md). G1 and G3
agents still running.

## 2026-12-06 07:44 — G1 candidate written; hostile check launched

after-grh/g1-residues-and-zero-count.md (Fable, candidate; commit
6736fa2): identity (2.1) unconditionally, with Z_2 = 0 identically
(the residues at s = 0 and s = 1 cancel under s -> 1-s) and Z_1 = 0
for odd chi, |Z_1| <= q^{-8} for even chi on the admissible weights;
the weighted zero count N(w) and the passage from Statement M to
Statement T (losses O(1/omega) + O(sigma/T)); the 1/q line of (2.2)
is O(y T_2^{3/2} L^5). Numerics in after-grh/scripts/g1/ (mpmath from
the user site of /usr/bin/python3). Independent hostile Fable check
running (after-grh/g1-hostile-check.md). G3 and the G4 hostile check
still running.

## 2026-12-06 08:01 — G4 HOLDS after repairs

Hostile check of G4 (after-grh/g4-hostile-check.md, Fable): HOLDS WITH
GAPS, one repairable error (the diagonal remainder of Prop 4.1 enters
(3.3) with the factor (q-1)/2 and exceeds the stated error); the
author repaired it (commit 1b118cc: unconditional delta =
(1/2 - theta)/2 - eps, under RH for zeta delta = min(1/2 - theta, 1/4)
- 3 eps) and fixed the minors; the check of the repairs: HOLDS. G4 is
proved for every theta < 1/2 with the constants of CGG (3.26)-(3.27).
One minor wording remains ("both losses at theta = 1/2" holds only
for the unconditional form), to be fixed in the consolidated text.

## 2026-12-06 08:05 — G1 hostile check: HOLDS WITH GAPS (minor)

after-grh/g1-hostile-check.md (Fable, independent): Z_2 = 0 identically
confirmed by two derivations; Z_1, the residue inventory, the heights
U_j, Prop 3.1 (N(w)) and Prop 3.2 (Statement M => Statement T, losses
O(1/omega) + O(sigma/T)) and the 1/q line of (2.2) hold. The identity
(2.1), both lines, was tested end to end against actual sums over zeros
of L(s,chi) for q = 5, even and odd chi, three windows: agreement
10^{-18}. Remaining, none affecting a statement: the STANDARD facts
(S1)-(S4) need page citations (Davenport) before the article; Lemma H
(the optimisation giving 19/27) is consumed, not checked here (the
value 19/27 at theta = 1/2 was recomputed in the G4 check); minor
constants (log sigma in one sum, 2 vs 2.15, x >= e for a_1).

## 2026-12-06 08:25 — G3 candidate written; hostile check launched

after-grh/g3-principal-main-term.md (Fable, candidate; commit 069d445):
the principal-character main terms Main_1, Main_2 equal BHB (4)-(5) /
CGG pp. 518, 521 with T/2pi -> (q-1) m(w) and log(T/2pi) -> L, relative
error O(log T_2/L), plus O(T_2^4 q^{1/2+2eps} y^{4eps} L^3) from the
contour shift. Route: Mellin integral of the kernel transform against
the Dirichlet series of the K = 1 part, shift to Re s = 1/2 + 2 eps
(G2(a) Theorem 6.1, RH for zeta), residue at s = 1; the kernel enters
only through W^(1) = m(w) and derivative bounds at s = 1, so the L^1
log-moment bound of the verification is not needed. With G4 the
coefficient is lambda(theta, P) exactly; 19/27 at theta -> 1/2.
Independent hostile Fable check running (after-grh/g3-hostile-check.md),
which also checks Lemma H of the feasibility note.

## 2026-12-06 08:43 — G3 hostile check: HOLDS WITH GAPS (minor); all gaps of paper 1 checked

after-grh/g3-hostile-check.md (Fable, independent): the K = 1 reduction
is an exact finite identity (tested to 1e-15); W^(1) = m(w) and the
derivative bounds hold, and the L^1 log-moment bound is not needed;
the contour shift converges absolutely; the Euler product and its
first-order matching re-derived; Q_1, Q_2 recomputed by two own routes
and equal to BHB (4)-(5) and CGG pp. 518, 521; Lemma H of the
feasibility note re-proved, including the branch A < 0; lambda = 57/64
and 19/27 at theta = 1/2 exact. Minor gaps with one-line repairs:
(2.2) of Prop 2.3 needs T_2 >= e^4; sigma >= 1 is used (Section 9
item 6 to be corrected); a false but unused absolute-convergence
sentence in Prop 4.1; constant slips (0.41/|tau|, tau_4(l),
q^{1/2+6eps}, A_q = 1 + O(q^{-4/5})). With G1, G2(a), G2(c), G3 and G4
all through a hostile check, every gap of paper 1 named in
cgg-family-feasibility.md and cgg-family-verification.md has a
checked proof; the minor repairs go into the consolidated text.

## 2026-12-06 08:54 — Prior art for paper 1: NOT FOUND

after-grh/prior-art-paper1-2026-12-06.md (Opus): no theorem or
announcement of 19/27, or anything as strong under GRH alone, for the
non-principal characters to one prime modulus at small or polylog
height, and no CGG-type mollified discrete moment for any Dirichlet
family. Must be cited: Liu (Hexagon 2611.00509v1; same family, bounded
height: 2/3 under GRH, 11/12 under GRH plus Hardy-Littlewood),
Hua-Yang (0.6725 unconditional), Wu 1206.1679 (Levinson mollifier,
averaged over moduli, 0.66433); the moduli-averaged results above 0.70
(CLLR, Sono, CGdL, Xu Prop. 3, Johns, D'Souza) forbid any claim of
"first above 0.68 for a Dirichlet family". Lin's Zenodo records
(24656859 and companions) give mollified twisted second moments at a
prime modulus: to be compared with G4. Servers: arXiv API and
math.NT listings 30 Nov-4 Dec, all 2559 Hexagon records, Zenodo, web,
GitHub, MathOverflow; not MathSciNet, zbMATH, Google Scholar.

## 2026-12-06 09:19 — Paper 1: first draft; hostile read launched

after-grh/paper1/cgg-family.tex (Opus, commit 49e1387): 26 pages,
tectonic clean, prose_lint clean. Theorem 1.1: for q prime and
(log q)^{1/2+eps_0} <= T <= (log q)^A, at least 19/27 - o(1) of the
zeros of the non-principal L(s,chi) mod q with |gamma| <= T are simple;
the forms of GRH used (chi mod q, psi of conductor <= q^theta, RH) are
covered by the Lean theorem. Writer's open items: the assembled proof
of the R_1 evaluation (Lemma 6.1) has had no hostile check; CGG
(5.11)-(5.12) cited, not rederived; a distinct-zero consequence
(0.84777, combining with the short paper's c_0) left in a comment for
Fredrik; CITE-CHECK markers (Davenport, Titchmarsh, Whittaker-Watson
locations; several bibliography entries). Inconsistencies reported in
the notes: G4 Lemma 2.3(d) "for all t" (restricted to |t| <= 1 in the
draft); kim-ep1-ceiling.md calls the short paper's prop:lp
"Proposition 3.1" (it is 2.1); the prior-art note's window (T, 2T]
against |gamma| <= T proved; the "forced" factor e^{25/(4 sigma^2)} of
G2(a) dropped. Fredrik (06/12): go on; ChatGPT review afterwards.
Hostile Fable read running (after-grh/paper1/HOSTILE-READ.md).

## 2026-12-06 09:54 — Paper 1: hostile read applied and checked; ChatGPT package ready

after-grh/paper1/HOSTILE-READ.md (Fable): verdict HOLDS (FATAL 0,
ERROR 2, GAP 1, MINOR 8, STYLE 5); Lemma 6.1 (R_1) re-derived by hand;
the constant chain recomputed exactly; every repair of the five gap
checks present. Applied by the writer (HOSTILE-READ-APPLIED.md, commit
050673b); the reader's check of the corrections: all 23 hunks PASS,
nothing else changed; the reader withdrew its claim that Kim's change
of variables is in the released version 2 of the short paper. Open:
textbook locations (Davenport, Titchmarsh, Whittaker-Watson), theorem
numbers of secondary citations, Lin's record title, the declared
citation of CGG (5.11)-(5.12). Reviewer memo
external-review/openai-review-prompt-paper1.md; PDF in
external-review/paper1-review/ for Fredrik's ChatGPT review.

## 2026-12-06 17:23 — Paper 1: ChatGPT review assessed; three repairs

Fredrik's ChatGPT review (OpenAI, "GPT-6.2" in the report;
external-review/paper1-referee-report-openai-2026-12-06.pdf, md5
467b1621...). 18 findings, assessed against the source in
after-grh/paper1/openai-critique-paper1.md: 7 ACCEPT, 5 PARTLY,
5 REJECT, 1 DEFER (explicit delta), 1 for Fredrik (condensing
Section 7). Real defects: the proof of lem:scaling discarded the
shifted w'-line while Re w = 1 (|y^{w+w'}| = y^{19/20}); moving w as
well crosses w = -w', whose residue is O(q L^{2-i}), inside the stated
error; lem:Ssum(a) asserted the O((log y)^{-2}) residue without the
cancellation; the diagonal of thm:twisted summed over all l although
the terms with q | l vanish (restored with a bound O(y)). Rejected:
finding 2 (the reviewer read \frac\epsilon4 as "4 eps"; the geometry
is correct; the fractions are now written with slashes). Our memo
misdescribed Remark 2.5, which prompted finding 5. Repairs applied in
2a1d1e7; hostile Fable check of the repairs launched.

## 2026-12-06 17:38 — Paper 1: the review of record is the 26-page original

Fredrik sent the chat's own print of the review
(external-review/paper1-referee-report-openai-2026-12-06-original.pdf,
26 pp.). The 11-page PDF assessed first agrees with it on findings 1-8
only; its findings 9-18 are different points. Assessment extended
(openai-critique-paper1.md, Part A). Applied: the height range of
Theorem 5.6 stated correctly in Section 1 (asymptotic for
|t| <= q^{1-2 theta-eps}); Lemma 6.6 by Cauchy's inequality with the
closed form 1 - (1+theta)^{-3}; Liu's Corollary 5 hypothesis made
precise; Dickinson (arXiv:2211.06264, read in its PDF: twisted second
moment for T >> q^eps, 0.382 simple on the line) added to Remark 1.2;
Xu's 0.7127406684 for zeta mentioned as unchecked. Fredrik decides on
O16 (GRH in the statement plus a Lean corollary) and O17 (Section 7).
The hostile check of the first repairs is still running; the new edits
go to the same reader afterwards.

## 2026-12-06 17:43 — Paper 1: GRH in the statement, unconditional corollary; Section 7 condensed

Fredrik delegated O16 and O17 ("Jag litar pa dig"). Theorem 1.1 and
Theorem 6.7 now assume GRH for Dirichlet L-functions (defined after
Theorem 1.1, modulus 1 included); Corollary 1.2 (cor:uncond) removes the
hypothesis by LFunction_eq_zero_re (Section 7). Section 7's Method
paragraph condensed; the detailed record kept verbatim in
after-grh/paper1/PROVENANCE.md. Build clean, 26 pp.

## 2026-12-06 17:44 — Paper 1: hostile check of the repairs

after-grh/paper1/REFEREE-REPAIRS-CHECK.md (Fable): the repairs of
lem:scaling, lem:Ssum and thm:twisted HOLD mathematically; all minor
edits, the rejections and the c3245a2 edits (Lemma 6.6 closed form,
height range, Liu, Dickinson, Xu checked against the sources) HOLD.
One ERROR in the text of the lem:scaling repair: after the w'-circle is
introduced, the w-shift does cross w = -w', which lies inside |w| = r_2;
replaced by the reader's text (shift w in the residue term first, then
write it as a w'-circle integral where |w| > r_3). Minor points applied:
"the pole alpha = -x" (alpha = -w is a zero), "<<" for y^{-1/20},
L >= 4 C_0 in the restored diagonal terms, Dickinson's moment is
integrated over T <= t <= 2T. The reader is asked to check 14ab81f
(GRH in the statement, corollary, Section 7) and this fix.

## 2026-12-06 17:47 — Paper 1: final check of the revision HOLDS

REFEREE-REPAIRS-CHECK.md, Section 9 (Fable): 14ab81f (GRH in the
statement, Corollary 1.2, condensed Section 7) and eca7074 (the
lem:scaling fix) HOLD. Minor points applied: GRH defined for primitive
characters (with modulus 1), which is exactly what the Lean theorem and
Section 7's identifications give; "three cases" in the proof of
Theorem 6.7. The paper HOLDS with respect to everything checked after
the OpenAI review. Remark 1.2 is now Remark 1.3 (labels unchanged).

## 2026-12-06 18:17 — Short paper v3: external review applied and checked

External review of v3 (external-review/short-v3-referee-report-openai-2026-12-06.pdf):
no error; three wording points applied (CKLL's GL(2) hypothesis not
covered by the Lean theorem; beta in Remark 5.1; "a recent preprint of
Kim"). Hostile check (V3-REVIEW-CHANGES-CHECK.md) HOLDS; its two fixes
and one optional point applied, including "Proposition 3.1" -> "2.1"
in the Zenodo description. Next: date line on release day, redaction
sweep, Zenodo form, Fredrik publishes. Also prepared: round-2 memo for
paper 1 (external-review/openai-review-prompt-paper1-round2.md).

## 2026-12-06 18:36 — Short paper v3: dated 6 December; release files; STAGING FREEZE

Fredrik: all dates today, 6 December 2026. Date line set; build clean,
14 pp. Release files: grh-family-simple-zeros.pdf (md5 29bfe8e9...),
grh-family-simple-zeros.tex (083c9c42...), certificate.py (fc216404,
unchanged), certificate.log (2de02f27, unchanged). Redaction sweep of
the four files: only the author's public e-mail on the title page (as
in versions 1 and 2); no private mail, tokens, letters or third-party
files. STAGING FREEZE: no change to these files before publication.

## 2026-12-06 20:16 — Short paper v3: Zenodo draft 24903044 filled; awaiting Publish

New version of record 24665041 (concept doi:10.5281/zenodo.24465530),
draft https://zenodo.org/uploads/24903044. Filled through the logged-in
browser session: version 3; publication date 2026-12-06; description
of version 2 with "version 3, 6 December 2026" and the paragraph
"Changes from version 2" of zenodo-description.md (read back: the
other five paragraphs are identical to version 2); related works
(cites) added: doi:10.1090/mcom/3990, doi:10.5281/zenodo.24779863,
arXiv:1908.04876 (the six of version 2 kept). Files read back by
checksum: grh-family-simple-zeros.pdf md5 29bfe8e9..., .tex 083c9c42...
(new); certificate.py fc216404..., certificate.log 2de02f27...
(imported from version 2, unchanged). Title, creator, licence
(cc-by-4.0), keywords, resource type, access (public) unchanged. DOI to
be minted by Zenodo at publication. Fredrik reads the draft and clicks
Publish.

## 2026-12-06 20:17 — Short paper v3 PUBLISHED: doi:10.5281/zenodo.24903044

Fredrik clicked Publish. Read back through the API: status published,
DOI 10.5281/zenodo.24903044, concept DOI 10.5281/zenodo.24465530,
version 3, publication date 2026-12-06, index 3 and latest; nine
related works; files by md5: grh-family-simple-zeros.pdf 29bfe8e9...,
grh-family-simple-zeros.tex 083c9c42..., certificate.py fc216404...,
certificate.log 2de02f27... (the release files of 8efb7a3). STAGING
FREEZE lifted.

## 2026-12-06 21:12 — Paper 1: round-2 external review applied and checked

ChatGPT round 2 (external-review/paper1-referee-report-openai-round2-2026-12-06.md,
verbatim from the chat): minor revision; the three round-1 repairs
accepted, the Lemma 4.6 objection withdrawn. Ten points checked and
applied (after-grh/paper1/openai-critique-paper1-round2.md), among them
a hypothesis missing from Theorem 5.6 (L >= 8 C_0; Lemma 5.7 L >= 32C +
16), contour convergence in Lemmas 4.15 and 5.5(a), conductor
1 < K <= q^theta, Liu and Dickinson made exact. Hostile check
(ROUND2-CHANGES-CHECK.md, Fable): HOLDS WITH MINOR POINTS; its three
fixes applied. 27 pp.

## 2026-12-06 21:34 — Paper 1: CITE-CHECKs resolved; Lemma 5.8 change checked

All nine CITE-CHECK comments settled against the sources
(after-grh/paper1/CITE-CHECKS.md, Opus): Davenport chapters (titles
only), Whittaker-Watson 12.32/12.33/13.6, Titchmarsh Theorem 14.2,
Pearce-Crump Section 8 confirmed; Dickinson's journal version
(Mathematika 70 (2024) e12239; numbering read only in arXiv v1) and
Lin's title and author added. The unsourced convexity bound in Lemma
5.8 (|t| > q) replaced by the partial-summation bound; hostile check
LEMMA58-CHECK.md (Fable): HOLDS. Open before arXiv: read Dickinson's
journal PDF in a browser.

## 2026-12-06 21:57 — Paper 1: O6 done, Lemma lem:delta (explicit delta)

The coefficients delta of the character decomposition (Section 4.3)
are now derived in the paper: delta(K,k,d,psi) = psi(-1) mu(k/dK)
psibar(k/dK) d/phi(k) for d | k/K, else 0 (DELTA-DERIVATION.md, Opus;
40-digit check, 17874 cases). Hostile check DELTA-CHECK.md (Fable):
HOLDS WITH MINOR POINTS, all applied; it also read CGG p. 510 and showed
the formula is CGG (5.12) for squarefree k. eq:decomp and eq:delta
unchanged up to final punctuation; Section 7's "not rederived" sentence
removed. Lemma numbers from Section 4.3 on shift by one. 27 pp.

## 2026-12-06 22:17 — Paper 1: Corollary cor:distinct (0.8477 distinct zeros) checked

Fredrik: yes to the distinct-zero corollary. Corollary 1.3: at least
(5 - c_0)/6 + 19/81 > 0.847773 of the zeros are distinct for
(log q)^(1+eps_0) <= T <= (log q)^A, from Corollary 1.2 and Theorem
1.1(ii) of the short paper (v3), as in CGdL Corollary 3 for zeta (read
at the source, p. 4). Hostile check DISTINCT-CHECK.md (Fable): HOLDS
WITH MINOR POINTS, both applied; the weighting is LP-optimal; no
recorded result above 0.8477 for one prime modulus (zeta and
conductor-averaged families have more). The earlier comment had the
inequality reversed. [Short] cited at version 3. 28 pp.

## 2026-12-06 23:17 — Paper 1 version 1: release files; STAGING FREEZE

Fredrik: release paper 1 on Zenodo today, as a record of its own.
Date line "Version 1, 6 December 2026"; Section 7 names the deposited
archive paper1-provenance.zip and the content commit 73a97b3319d0
(O18); stamp commit 6f8fc9154aa2. Build clean, 28 pp. Release files:
cgg-family.pdf (md5 96440dca...), cgg-family.tex (1c887698...),
paper1-provenance.zip (4bd40488..., 43 files exported blob by blob from
73a97b3319d0: the G-notes and their hostile checks, the feasibility
note and its verification, the prior-art search, after-grh/paper1/
without the paper and the Zenodo description, after-grh/scripts/, and
the two ChatGPT reports of record). These files are under the
export-ignore line for after-grh/ in .gitattributes; their deposit is
Fredrik's decision, asked before Publish. Redaction sweep of all three
files: only the author's public e-mail; no private mail, tokens,
letters or third-party papers. Zenodo description:
after-grh/paper1/zenodo-description.md. STAGING FREEZE: no change to
these files before publication.

## 2026-12-06 23:18 — Paper 1 version 1: Zenodo draft 24908201 filled; awaiting Publish

New record of its own, draft https://zenodo.org/uploads/24908201,
created through the logged-in browser session from
after-grh/paper1/zenodo-description.md: preprint; title as in the
paper; creator Prüzelius, Fredrik (ORCID); publication date 2026-12-06;
version 1; cc-by-4.0; five keywords; description of five paragraphs
(read back identical); eight related works (cites): arXiv:1302.5018,
1810.08843, 2608.16034, 2609.27808, doi:10.1112/mtk.12239,
10.5281/zenodo.24903044, 10.5281/zenodo.24264790, Sutherland's page.
Files read back by checksum: cgg-family.pdf 96440dca..., cgg-family.tex
1c887698..., paper1-provenance.zip 4bd40488...; preview cgg-family.pdf.
Access public; DOI: "No, I need one" (minted at publication). Saved
without error. Fredrik reads the draft, decides on the archive (the
after-grh/ export-ignore line) and clicks Publish.

## 2026-12-06 23:25 — Paper 1 version 1 PUBLISHED: doi:10.5281/zenodo.24908201

Fredrik clicked Publish (22:24 UTC). Read back through the API: status
published, DOI 10.5281/zenodo.24908201, concept DOI
10.5281/zenodo.24908200, version 1, publication date 2026-12-06,
public; files by md5: cgg-family.pdf 96440dca..., cgg-family.tex
1c887698..., paper1-provenance.zip 4bd40488... (the release files of
6f8fc91 / 73a97b3). Publishing the archive was Fredrik's decision on
the after-grh/ export-ignore line; .gitattributes notes it. STAGING
FREEZE lifted.

## 2026-12-06 23:33 — 2.6-draft: ChatGPT review submitted automatically

First automated external review (Fredrik's yes, 6 December): Claude
opened chatgpt.com in Fredrik's logged-in Chrome (new tab), chose the
model "6 Pro" at the highest reasoning setting (Fredrik: a stronger
model than for paper 1 is fine), attached
external-review/v26-review/family-theorem-v2.6-draft.pdf (md5
c6fa32df...) and family-theorem-2.5.1-to-2.6.diff.txt (5b025c31...),
pasted the message of external-review/openai-review-prompt-v26.md
(3998 characters, read back before sending) and sent it. Chat:
https://chatgpt.com/c/6b15e293-9ff4-83ed-99b4-7b33b8b2798b. The answer
is to be read from the page and saved verbatim as
external-review/openai-report-v26.md.

## 2026-12-06 23:54 — 2.6-draft: ChatGPT 6 Pro report received (automated)

The answer was finished after about 20 minutes; copied with the
page's own copy button (Markdown) and saved unchanged as
external-review/openai-report-v26.md (md5 97c66f4d..., 36 804 bytes).
No copy/paste by Fredrik. Verdict of the report: the J1 bandwidth and
the rate hold (C >= 2 + eps_0 exactly what A5 needs); Remark 3.6
essentially correct; certified values used in the right directions
(certificates not seen); "major revision of the claims and
presentation": 20 findings, among them the 0.6819 ceiling stated too
broadly (5), the higher-moment sentence (6), a sign in B.7 (7), a
circular reference B.6/B.7 (8), Part II's ZFS => P(lambda) not proved
in the text (13), CLLR on the line (15), and currency updates (16-20:
GRH proved, Liu, the two new prime-modulus papers, D'Souza, Xu). Next:
verify each finding against the text and the sources, assessment in
external-review/openai-critique-v26.md.

## 2026-12-07 00:50 — 2.6-draft: ChatGPT 6 Pro review applied and checked

Assessment (Fable, external-review/openai-critique-v26.md): of 20
findings, 14 accepted (8 with a better repair), none rejected, 6 for
Fredrik. Fredrik delegated those before the night; decided by Claude
(recorded in the critique file, reversible): Part II option A (Theorem S
unchanged under ZFS; the text says ZFS now holds by the Lean theorem and
that ZFS => P(lambda) is in the repository only, so no unconditional
claim); dated currency sentences on Liu, the two new papers (19/27 only
for |gamma| <= T), D'Souza and Xu. Applied by Opus (d2fe3d8; record
external-review/v26-changes-applied.md); hostile check (Fable,
audit-25/V26-CHANGES-CHECK.md): HOLDS WITH MINOR POINTS, six applied.
Checker PASS, 54 pp. Date line 7 December 2026. Release still waits for
Fredrik's word.

## 2026-12-07 02:13 — Night of 6-7 December: literature, variants, paper 2

On Fredrik's word (work on overnight; literature and new variants
welcome). All results below are agent mathematics with one hostile
Fable check each; none is cited anywhere yet.
- Literature sweep 3-7 December (after-grh/prior-art-recheck-2026-12-07.md):
  nothing affects the three works; nobody cites them yet.
- Variants (after-grh/variants-scouting-2026-12-07.md, ranked) and the
  hostile check of two (variants-hostile-check-2026-12-07.md): 2b, at
  least 6/7 - o(1) of chi mod q have ord_{1/2} L(s, chi) <= 1 (Hughes-
  Rudnick variance + Cantelli; known so far: 3/4), HOLDS, prior art not
  found; 3b, 19/27 down to bounded height, FEASIBLE.
- 3b written out (after-grh/paper1-bounded-height.md, Theorem 1.1':
  every fixed T_0 <= T <= (log q)^A) and hostile-checked (HOLDS WITH
  GAPS; three small gaps, repairs adopted in the note). Candidate for a
  version 2 of paper 1 (Fredrik's decision).
- Paper 2: error terms E1-E3 and 5.2 (after-grh/paper2-error-terms.md;
  check HOLDS WITH GAPS, two one-line repairs adopted) and the main term
  in the form of paper 1 (after-grh/paper2-main-term.md; check HOLDS
  WITH GAPS, constant 0.70736457689990706 reproduced independently in
  exact rationals). Remaining: X1 and X6 (being written), then a
  consolidated text.

## 2026-12-07 05:07 — Paper 2: X1/X6 checked; family identity tested numerically

X1 and X6 (after-grh/paper2-x1-x6.md; Theorem 2.5: at least
0.70736457689990 - o(1) of the zeros simple, (log q)^{1/2+eps_0} <= T
<= (log q)^A; Corollary 2.6 via the Lean theorem): hostile check HOLDS
WITH GAPS, four small repairs adopted, certificate re-implemented
independently. Every link of paper 2 is now written and checked once.
The exact contour identity of the main-term note (Proposition 1.1)
was tested against numerically found zeros at q = 11 (two weights), 13
and 17 (after-grh/paper2-identity-test.md; script and outputs in
after-grh/scripts/paper2/): agreement 7e-17 to 6e-16, per character
and in the family; a wrong-parity control misses by 1e-2. Next, on
Fredrik's word: the consolidated paper 2.

## 2026-12-07 06:50 — 2.6 release built; STAGING FROZEN

Fredrik: "Vi kör!" (7 December). Snapshot sweep: PLAN-ARCHIVE.md
export-ignored (correspondence deliberation of August-November); two
paraphrases of a private reply removed from this log and PLAN; the new
PDFs in the snapshot are the author's own and AI reports only. Release
dance: content commit 8c80567 (the build id), id-bump, PDFs 230d3b5
(54 and 22 pages; build id inside both PDFs; checker PASS; two overfull
vboxes under 2 pt). Staging, frozen (~/Downloads/zeta-2.6-staging/):
family-theorem-v2.6.pdf md5 8b6fac34..., review-package-v2.6.pdf
7a82f598..., zeta-explorations-snapshot-230d3b5.tar.gz 16.9 MB,
215f910d... (git archive of 230d3b5; 698 entries; no letters/,
PLAN-HUMAN.md, PLAN-ARCHIVE.md, after-grh/ or listed third-party PDF).
Description: audit-25/zenodo-description-26.md. STAGING FREEZE: no
change to these files before publication.

## 2026-12-07 06:52 — 2.6: Zenodo draft 24917023 filled; awaiting the tarball and Publish

New version of record 24264790 (concept doi:10.5281/zenodo.21980224),
draft https://zenodo.org/uploads/24917023, filled through the logged-in
browser session: version 2.6-draft; publication date 2026-12-07;
description of 2.5 with the 2.6 paragraph prepended and the Files
paragraph replaced (audit-25/zenodo-description-26.md; read back
identical); related works: the six of 2.5 plus cites arXiv:2611.34546,
10.5281/zenodo.24903044, 10.5281/zenodo.24908201, Sutherland's page,
arXiv:math/9811068 (eleven). Files read back by md5:
family-theorem-v2.6.pdf 8b6fac34..., review-package-v2.6.pdf
7a82f598... (preview: the manuscript). Remaining, Fredrik's: drag
~/Downloads/zeta-2.6-staging/zeta-explorations-snapshot-230d3b5.tar.gz
(16.9 MB, md5 215f910d...) into the draft and click Publish.

## 2026-12-07 06:55 — 2.6 PUBLISHED: doi:10.5281/zenodo.24917023, WITHOUT the snapshot tarball

Fredrik clicked Publish. Read back through the API: status published,
DOI 10.5281/zenodo.24917023, concept 10.5281/zenodo.21980224, version
2.6-draft, publication date 2026-12-07, index 7 and latest; eleven
related works; files by md5: family-theorem-v2.6.pdf 8b6fac34...,
review-package-v2.6.pdf 7a82f598.... The tarball
zeta-explorations-snapshot-230d3b5.tar.gz is NOT on the record, while
the description's Files paragraph names it. Files cannot be added to a
published version. Options for Fredrik: a new version (2.6, same files
plus the tarball), or a metadata edit of the Files paragraph. STAGING
FREEZE kept until decided.

## 2026-12-07 06:56 — 2.6 repair: new version 24917153 drafted for the snapshot

Fredrik: the tarball was missed. New version of 24917023, draft
https://zenodo.org/uploads/24917153: the two PDFs imported from
24917023 (md5 equal), version 2.6-draft, date 2026-12-07, eleven
related works, description of 24917023 with one sentence first: this
version adds the snapshot omitted from doi:10.5281/zenodo.24917023; the
PDFs and the text are identical. Remaining, Fredrik's: drag
zeta-explorations-snapshot-230d3b5.tar.gz (md5 215f910d...), wait for
the upload to finish, click Publish.

## 2026-12-07 06:59 — 2.6 complete: doi:10.5281/zenodo.24917153 (with the snapshot)

Fredrik published the repair version. Read back: status published, DOI
10.5281/zenodo.24917153, concept 10.5281/zenodo.21980224, version
2.6-draft, index 8 and latest; files by md5:
zeta-explorations-snapshot-230d3b5.tar.gz 215f910d... (16 911 912
bytes), family-theorem-v2.6.pdf 8b6fac34..., review-package-v2.6.pdf
7a82f598.... Option A (Fredrik): the description of 24917023 gets one
first sentence pointing to 24917153 for the snapshot; edit draft
prepared (metadata only), Fredrik clicks Publish on it. STAGING FREEZE
lifted.

## 2026-12-07 07:08 — 2.6: version 24917023 annotated

Fredrik published the metadata edit of 24917023. Read back: its
description opens with the sentence pointing to
doi:10.5281/zenodo.24917153 for the snapshot; no open draft. 2.6 is
done.

## 2026-12-07 10:09 — Paper 2: hostile read applied; prior-art search NOT FOUND

after-grh/paper2/xu-family.tex (20 pp.): hostile Fable read HOLDS WITH
MINOR POINTS (after-grh/paper2/HOSTILE-READ.md), all points applied
(a300896). Dedicated prior-art search (Opus,
after-grh/prior-art-paper2-2026-12-07.md): NOT FOUND; no transfer of
Xu's test to Dirichlet L-functions, nothing above 19/27 at one modulus.
Must cite: Knausgard (alphaXiv, 27 November 2026), who found the same
coupling independently for zeta; added to the paper with a search
paragraph in Section 7 (CITE-CHECK: the alphaXiv URL). Paper 2 waits
for Fredrik: title, ChatGPT review, release.

## 2026-12-07 13:03 CET — Paper 2: automated ChatGPT review submitted

Fredrik's yes (7 Dec): title kept ("Simple zeros of Dirichlet L-functions to a prime modulus: Xu's local multiplicity test in the family"), automated review, then release. Memo external-review/openai-review-prompt-paper2.md; files in external-review/paper2-review/ (xu-family.pdf at 8a9e523, md5 472f1e05...; certificate.py; certificate.log; cgg-family.pdf). Submitted through Fredrik's browser to ChatGPT 6 Pro at the highest reasoning setting, new chat https://chatgpt.com/c/6b16a06f-1878-83ed-b199-1249eabe3bbd. The answer goes verbatim to external-review/openai-report-paper2.md, the assessment to external-review/openai-critique-paper2.md.

## 2026-12-07 13:32 CET — Paper 2: ChatGPT 6 Pro review received, assessed, applied

Report verbatim in external-review/openai-report-paper2.md (10 min 58 s; verdict favourable after corrections, certificate reproduced byte for byte, main term matches Xu (5.2), no structural defect). Assessment external-review/openai-critique-paper2.md: all nine findings verified against the text and sources and accepted (Prop. 5.1 now for admissible triples with the n = 1 coefficient; Lemma 2.2 log factor; ell_kappa slab; Remark 1.3 CLLR height scale against CLLR arXiv:1211.6725v2, Kim and Liu wording; Section 7 argument-principle wording; weight restated in Section 2.1); one further error found in the check (CLLR pair correlation is Theorem 2, not 1.1). Theorem 5.6 proof fixes epsilon. Fable hostile read of the diff: HOLDS WITH MINOR POINTS, three points applied. Rebuilt: 21 pp., no errors or overfull boxes, prose-lint 0 blocklist hits. Next: release preparation (provenance archive, Knausgard CITE-CHECK, version stamp, redaction sweep), Zenodo on Fredrik's Publish.

## 2026-12-07 13:36 CET — Paper 2 version 1: release files; Zenodo draft 24934019 filled; STAGING FREEZE

Release preparation on Fredrik's "Kör på" (review, then Zenodo). Knausgard CITE-CHECK resolved (alphaXiv URL answers 200 with the paper's title; pinpoint Section 1). New after-grh/paper2/PROVENANCE.md (entry point of the archive); the check scripts and outputs of the three notes and their hostile checks, which had stayed in the session scratchpad, committed under after-grh/scripts/paper2/checks/ (p2work, hc, p2main, x16). Content commit 92038a72063e; stamp commit d83f0b5e469b ("Version 1, 7 December 2026"; Section 7 names paper2-provenance.zip at 92038a72063e; the GAP comment removed). Build clean, 21 pp. Release files: xu-family.pdf (md5 7c775d65...), xu-family.tex (dca87174...), certificate.py (92d72a71...), paper2-provenance.zip (7c6cfac5..., 59 files exported blob by blob from 92038a72063e: the three notes and their hostile checks, the two mixed-moment notes, the identity test, the prior-art search, after-grh/paper2/ without the paper and the Zenodo description, after-grh/scripts/paper2/, and the three files of the ChatGPT review). Redaction sweep of the archive: only the author's public e-mail; no private mail, tokens, letters or third-party papers. These files are under the after-grh/ export-ignore line; their deposit is Fredrik's decision at Publish, as for paper 1.

Zenodo: new record of its own, draft https://zenodo.org/uploads/24934019, from after-grh/paper2/zenodo-description.md: preprint; title as in the paper; creator Prüzelius, Fredrik (ORCID); 2026-12-07; version 1; cc-by-4.0; five keywords; four-paragraph description; seven related works (cites): arXiv:2611.34546, 10.5281/zenodo.24908201, 10.5281/zenodo.24903044, arXiv:2608.16034, arXiv:1302.5018, arXiv:1211.6725, Sutherland's page. Files read back by md5 (all four match); preview xu-family.pdf; public; DOI "No, I need one". Saved without error. STAGING FREEZE: no change to the release files before publication. Fredrik reads the draft and clicks Publish.

## 2026-12-07 14:33 CET — Paper 2 version 1 PUBLISHED: doi:10.5281/zenodo.24934019

Fredrik published draft 24934019 (decision included: paper2-provenance.zip, files under the after-grh/ export-ignore line, is public, as for paper 1). Read back through the API: DOI 10.5281/zenodo.24934019, concept DOI 10.5281/zenodo.24934018; published, public record and files; publication date 2026-12-07; version 1; title as in the paper; seven related works as drafted. Files by md5, all as staged: xu-family.pdf 7c775d65c32bcfecc03a360307150ffe (279 316 bytes), xu-family.tex dca8717454337dcdfa8777e8a4094879, certificate.py 92d72a71368bf4db3b9f9fd3c8705b18, paper2-provenance.zip 7c6cfac582980ddf5f83b5dcf0aa15d4; preview xu-family.pdf. .gitattributes comment, PLAN.md and after-grh/paper2/zenodo-description.md updated. STAGING FREEZE lifted. Next: paper 1 version 2 (Theorem 1.1' at bounded height, the 6/7 remark).

## 2026-12-07 14:42 CET — Paper 1 version 2 started

Fredrik's yes (7 Dec, "Ja, kör!"). Scope: Theorem 1.5 (19/27 at bounded height, from after-grh/paper1-bounded-height.md with every repair of its hostile check), Remark 1.6 (6/7 of the characters have ord_{1/2} <= 1, from variants-hostile-check-2026-12-07.md Part 1), Remark 1.4(c) (the CLLR weighting, item 5 of openai-critique-paper2.md), title without "at polylogarithmic height". Decision (coordinator, delegated): the numbering of Sections 1-6 is frozen, since paper 2 cites paper 1 by number; the new theorem follows Remark 1.4 and the proof is a new Section 7 of replacements; provenance becomes Section 8. The check scripts of the note and its hostile check, which stayed in the session scratchpad, committed under after-grh/scripts/paper1-v2/checks/. Draft (Opus) and a dedicated prior-art search (Opus, Hexagon included) running in parallel.

## 2026-12-07 14:57 CET — Paper 1 version 2: prior-art search NOT FOUND

after-grh/prior-art-paper1-v2-2026-12-07.md (Opus; servers and queries listed there: arXiv, Hexagon, Zenodo, zbMATH Open, Google Scholar through the browser, GitHub, Crossref, Internet Archive, web; MathSciNet not searched). (A) 19/27 at bounded height: NOT FOUND; Hua-Yang Theorem 2.1 already gives 0.6725007 unconditionally at bounded height ((T, 2T], sharp), so 19/27 is not the first constant above 2/3 there. (B) 6/7 at the central point: NOT FOUND as a statement; Murty 1990 obtained and read (average order only); new to cite: Kandhil-Languasco-Moree arXiv:2411.19762 Theorem 6 (GRH plus pair correlation, much stronger), Özlük 1996 (averaged over moduli). Must-cite list passed to the writer.

## 2026-12-07 15:04 CET — Paper 1 version 2: draft (candidate)

after-grh/paper1/cgg-family.tex drafted by Opus (39 pp.; notes and deleted-fact ledger in after-grh/paper1/WRITER-NOTES-v2.md): title without "at polylogarithmic height"; Theorem 1.5 (bounded height), Remark 1.6 (central point, 6/7), Remark 1.4(a) Hua-Yang at bounded height, 1.4(c) weight wording checked for CLLR, CGdL Theorem 5 and Xu Proposition 3 (Sono16 not read, so not covered by the wording) and Özlük without a constant (CITE-CHECK); new Section 7 (results 7.1-7.17) with all repairs of paper1-bounded-height-hostile-check.md; rem:range rewritten; provenance now Section 8 with a GAP for the archive. Two further points the writer found in the note: the diagonal bound of Proposition 3.2' has sigma^{-m-3}, not sigma^{-m-2} (covered by the note's final bound); Theorem 4.18' needs T <= L^A, not T <= q (Proposition 7.7(d) stated so). Coordinator's check: v1 and v2 built from scratch; all 82 labels of v1 keep their numbers except sec:prov (7 -> 8); no errors, overfull boxes or undefined references. Candidate until the hostile Fable read.

## 2026-12-07 15:29 CET — Paper 1 version 2: hostile read HOLDS WITH MINOR POINTS, applied

after-grh/paper1/HOSTILE-READ-v2.md (Fable): Section 7 re-derived with explicit constants, own list of the places in Sections 2-6 where the old weight and the lower limit enter (all covered); Remark 1.6 and Remark 1.4 against the sources; all eight check scripts rerun, every number reproduced; numbering of Sections 1-6 confirmed. Both errors of the note found by the writer confirmed (the earlier hostile check had repeated the first). Seven one-clause points, none changing a statement or constant, all applied. Next: automated ChatGPT 6 Pro review.

## 2026-12-07 15:31 CET — Paper 1 version 2: automated ChatGPT review submitted

Memo external-review/openai-review-prompt-paper1-v2.md (Tasks A-F on Section 7, Remark 1.6, Remark 1.4, Section 8); files in external-review/paper1-v2-review/ (cgg-family-v2-draft.pdf at 668a5f7, md5 a5cdc967...; weight_checks.py, ef_check.py, wout_check.py). Submitted through Fredrik's browser to ChatGPT 6 Pro at the highest reasoning setting, new chat https://chatgpt.com/c/6b16c30a-42a8-83eb-a98f-6aea0163685b. The answer goes verbatim to external-review/openai-report-paper1-v2.md, the assessment to external-review/openai-critique-paper1-v2.md.

## 2026-12-07 15:51 CET — Endorsement route decided

Fredrik asked how to obtain a math.NT endorsement. Endorsement attaches to the author in math.NT, so one paper suffices; paper 1 is the one to show (standard analytic number theory, theorem stated under GRH, written under the math-prose contract). Fredrik: extra review before it is shown. Plan recorded in PLAN.md (arXiv readiness of paper 1: referee-persona cold read, restructured arXiv edition with a hostile check, open CITE-CHECKs and Dickinson, ChatGPT review; then the letter as a draft).

## 2026-12-07 15:54 CET — Paper 1 version 2: ChatGPT 6 Pro review received and assessed

Report verbatim in external-review/openai-report-paper1-v2.md (10 min 20 s): no fatal error; Theorem 1.5 and Remark 1.6 proved as stated; q = 5 identity reproduced independently. Assessment external-review/openai-critique-paper1-v2.md: eight findings, all verified; seven applied (Section 7.6 opening on Lemma 5.2(d); GRH uses; prime-power estimate and Cantelli centring in Remark 1.6; conductor weight and Phi-hat in 1.4(c); Johns and D'Souza described with weights and heights; Section 8 test description), the eighth (structure) deferred to the arXiv edition; BPZ Theorem 1.2 added to Remark 1.6. Applied in the working tree (39 pp., clean build); hostile Fable check of the diff running. arXiv rules checked and recorded in PLAN.md (rate limit of two submissions a month since 1 October 2026).

## 2026-12-07 16:12 CET — Paper 1 version 2: release files; Zenodo draft 24942381 filled; STAGING FREEZE

Hostile check of the review changes (Fable, in external-review/openai-critique-paper1-v2.md): HOLDS WITH MINOR POINTS, four points applied (5ae9926). PROVENANCE.md extended with a "Version 2" section; content commit 3e1df5c4a622; stamp commit 3ae4aa5d3893 ("Version 2, 7 December 2026"; Section 8 names paper1-provenance.zip at 3e1df5c4a622; GAP removed). Build clean, 39 pp. Release files: cgg-family.pdf (md5 471db45a...), cgg-family.tex (ce52cd5e...), paper1-provenance.zip (7f84121a..., 63 files exported blob by blob from 3e1df5c4a622: the 43 files of version 1's archive, whose list was read from the published archive (md5 4bd40488..., as recorded), and 20 files of version 2: variants scouting and check, the bounded-height note and its check, the prior-art search, WRITER-NOTES-v2, HOSTILE-READ-v2, the three files of the ChatGPT review, after-grh/scripts/paper1-v2/checks/). Redaction sweep: only the author's public e-mail. These files are under the after-grh/ export-ignore line; their deposit is Fredrik's decision, as for version 1.

Zenodo: new version of the paper 1 record (concept 10.5281/zenodo.24908200), draft https://zenodo.org/uploads/24942381, from the "Version 2" part of after-grh/paper1/zenodo-description.md: title without "at polylogarithmic height"; 2026-12-07; version 2; cc-by-4.0; keyword one-level density added; five related works added (Hughes-Rudnick, BPZ, Zhao, KLM, CLLR); description of five paragraphs. Files read back by md5 (all three match); preview cgg-family.pdf; public; DOI "No, I need one". Saved. STAGING FREEZE: no change to the release files before publication. Fredrik reads the draft and clicks Publish.

## 2026-12-07 16:56 CET — Paper 1 version 2 PUBLISHED: doi:10.5281/zenodo.24942381

Fredrik published draft 24942381 (decision included: the archive's files under the after-grh/ export-ignore line are public, as for version 1). Read back through the API: DOI 10.5281/zenodo.24942381, concept 10.5281/zenodo.24908200; published, public; version 2, 2026-12-07; title without "at polylogarithmic height"; the record lists 24942381 (version 2, latest) and 24908201 (version 1). Files by md5, all as staged: cgg-family.pdf 471db45a6816768737012af4a752c5cf, cgg-family.tex ce52cd5e1acfb5374cfc6edf33b87d24, paper1-provenance.zip 7f84121acad893c981b02b27015faa3c; preview cgg-family.pdf. .gitattributes comment, PLAN.md and the Zenodo description updated. STAGING FREEZE lifted. Next: arXiv readiness of paper 1 (PLAN.md).

## 2026-12-07 17:10 CET — Paper 1: cold referee read for the arXiv edition

after-grh/paper1/REFEREE-COLD-READ.md (Fable, referee persona, read the paper before any project note): no error found in what it re-derived (contour identity, Lemmas 4.1-4.2, Proposition 4.3, Lemma 4.6, Propositions 4.11, 4.15, Lemma 5.5(a), lambda(theta, P) and the optimisation to 19/27, the (s(1-s))^k holomorphy, w <= W_out); moderate interest; acceptance after a major presentation revision. Main items: one theorem, one weight, one proof (outline of 26-28 pp.); no stated result resting on an unrefereed deposit (Corollary 1.3, Remark 1.4(b)); Section 8 to a short end note, the Lean status in three sentences; Section 3 constants as <<_k; Remark 1.6 as a self-contained proposition or a separate note; shorter Remark 1.4 and abstract; seven moderator triggers with avoidances. Decisions for Fredrik: Corollary 1.3, the presentation of GRH/Lean, Remark 1.6, the length of the provenance note.

## 2026-12-07 20:26 CET — Paper 1: citation checks for the arXiv edition

after-grh/paper1/CITE-CHECKS-v2.md (Opus): Sono16 CONFIRMED in the publisher PDF (Theorem 1.1, 0.93228..., CLLR's weight exactly), so 1.4(c) can say "all with this weight"; Dickinson's Mathematika version (open access) has the numbering and statements of arXiv v1; Özlük 1996 NOT OBTAINED (Elsevier open archive behind a CAPTCHA; Fredrik can open it), its family (all characters to q <= Q, weight 1/phi(q), bounded height, 11/12) confirmed from three secondary accounts; journal data now known for Zhao (JNT 292, 2027), KLM (Math. Ann. 394, 2026), BHB, BPRZ, Wu. To be applied in the arXiv edition, not in the released Zenodo version 2. Fredrik's question on citing Zenodo from arXiv: no rule against it; the referee's point was the number of non-journal deposits and Corollary 1.3 resting on the author's own unrefereed paper; recommendation revised to keep Corollary 1.3 with the DOI.

## 2026-12-07 21:01 CET — Paper 1 arXiv edition: Fredrik's decisions; rewrite started

Decisions (asked with each point labelled as the referee's judgement, not a rule): GRH-conditional main theorem plus a three-sentence Lean remark; the central-point result as a proposition in its own short section with a self-contained variance bound; the provenance section as a short note with the archive DOI; Corollary 1.3 kept with the short paper's DOI. Rewrite into after-grh/paper1-arxiv/ started (Opus); the released Zenodo text is not touched.

## 2026-12-07 21:33 CET — Paper 1 arXiv edition: draft (candidate)

after-grh/paper1-arxiv/cgg-family-arxiv.tex (Opus; 31 pp., clean build, prose-lint 0 blocklist hits; WRITER-NOTES.md with the result map, the deleted-fact ledger and eleven places where an argument changed: c = 3/2 throughout with the strip -1/2 <= Re s <= 3/2; holomorphy of H at s = 1 by pole orders; the congruence classes in Lemma 7.1 (q^{-1/2+eps}); Section 3 constants as <<; omega fixed; Lemma 4.15 residue at w = -w'; Proposition 4.16 residue table checked with sympy; Lemmas 4.7, 4.11 as citations of Titchmarsh; Lemma 5.2 reduced; the variance of Proposition 8.1 proved in the text; Corollary 1.3 under GRH). Released Zenodo text untouched. Candidate until the hostile Fable read.

## 2026-12-07 21:53 CET — Paper 1 arXiv edition: hostile read HOLDS WITH MINOR POINTS, applied

after-grh/paper1-arxiv/HOSTILE-READ.md (Fable): the eleven changed arguments re-derived (c = 3/2 throughout, H at s = 1, Lemma 7.1, Lemma 4.15, Lemmas 4.7 and 4.11 as citations, omega fixed, Corollary 1.3 under GRH); Proposition 4.16's residue table and 19/27 (lambda = 57/64) confirmed independently of the writer's script; the merge loses no hypothesis or remainder factor; 31 ledger entries checked; Section 8's variance bound re-derived against Hughes-Rudnick; Remark 1.2 matches Sutherland's page. Seven one-clause points applied (32 pp., clean build). Next on the plan: ChatGPT review of this edition; then the endorsement letter (draft).

## 2026-12-07 21:54 CET — Paper 1 arXiv edition: automated ChatGPT review submitted

Memo external-review/openai-review-prompt-paper1-arxiv.md (Tasks A-E; E asks for a verdict as arXiv moderator for math.NT); file external-review/paper1-arxiv-review/cgg-family-arxiv.pdf (8399d8e, md5 4c4fe518...). Submitted to ChatGPT 6 Pro at the highest reasoning setting, new chat https://chatgpt.com/c/6b171cf0-6210-83ed-a84f-fc9e7fdf5247. (The memo-wording commit before this entry went out without the session trailer.)

## 2026-12-07 22:16 CET — Paper 1 arXiv edition: ChatGPT 6 Pro review received and assessed

Report verbatim in external-review/openai-report-paper1-arxiv.md (9 min 46 s). As referee: minor revision, no fatal error (19/27, lambda = 57/64, the residue table, the pole orders, K <= q^{7/omega^2}, Section 8 recomputed). As arXiv moderator for math.NT (its application of the published policy, not an arXiv decision): accept subject to endorsement; no basis for math.GM or a hold. Assessment external-review/openai-critique-paper1-arxiv.md: six findings accepted (a local gap in the Cauchy step of Lemma 5.8, repaired with C_0 = 3; <<_q in Lemma 8.2; BPRZ's strict exponent; Kim's ceiling restricted to the linear-programming bound; 1/4 + O(1/log q); the packing clause), one not acted on (abstract and note length, within Fredrik's decision). Applied in the working tree (32 pp., clean build); hostile Fable check of the diff running.

## 2026-12-07 22:23 CET — Paper 1 arXiv edition: review changes checked and applied; readiness done

Hostile Fable check of the review changes (in external-review/openai-critique-paper1-arxiv.md): HOLDS WITH MINOR POINTS; the new Cauchy step of Lemma 5.8 (C_0 = 3, L >= 24) verified, BPRZ and Wu checked in their sources; a stray word in the closing note and the BPZ clause fixed. 32 pp., clean build. The four arXiv-readiness items of PLAN.md are done. The Zenodo text (version 2) keeps the C_0 = 1 gap in the proof of Lemma 5.8; recorded in PLAN.md as an erratum for any later Zenodo version.

## 2026-12-07 23:08 CET — Paper 1 arXiv edition: style review, internal and external, in parallel

Fredrik asked whether the style is right (no repetition and the like, as in the declined August text) and asked for a review "both internally and with ChatGPT" against those criteria. Internal: Fable style reviewer (math-prose verification step 3 plus the deduplication pass, the three complaints as explicit criteria, mathematics frozen), report to after-grh/paper1-arxiv/STYLE-REVIEW.md. External: ChatGPT 6 Pro, memo external-review/openai-review-prompt-paper1-arxiv-style.md, same PDF (d924b68, md5 35a7e784...), chat https://chatgpt.com/c/6b172e59-6eac-83ed-b2a4-41fe83ef3a32. Neither sees the other; the two are merged in after-grh/paper1-arxiv/STYLE-MERGE.md and applied with a math-freeze check.

## 2026-12-07 23:32 CET — Paper 1 arXiv edition: the two style reviews disagree; Fredrik's decisions

Internal (Fable): the three complaints not triggered, 25 tightening edits. External (ChatGPT 6 Pro): all three apply in part, uneven level strongest (standard material proved in detail: Lemma 2.1 background, Lemma 4.6's reconstruction of CGG's decomposition, Lemma 5.2(c)'s digamma numerics, Proposition 6.1's explicit formula; a new step terse: Proposition 4.14's Euler product). Stage 1 (prose, mathematics frozen) running. Fredrik ("Kör på dina rekommendationer och steg 2"): Remark 1.2 reduced to one sentence after Theorem 1.1 pointing to a remark at the end that keeps the full Lean statement; the abstract sentence and the title-page footnote stay; the preparation note stays as it is; stage 2 (level) to be done, then at most one more review round with a different angle, without spinning.

## 2026-12-07 23:52 CET — Paper 1 arXiv edition: style stage 2 (level)

Standard proofs moved unchanged to Appendix A (Lemmas 2.1, 3.1, 3.6, 5.2(c)) and Appendix B (Proposition 6.1); Lemma 4.6 compressed to a citation of CGG (5.11)-(5.12) with the squarefree specialisation and the twist, checked against the page images of CGG pp. 509-510 and numerically; Proposition 4.14 Euler-product step written out (sympy and numerical checks; the proof gives O(p^{-7/5}), the statement keeps the verified 6/5, coordinator); Remark 1.2 moved to a final Section 9 with one sentence after Theorem 1.1 (Fredrik). Record after-grh/paper1-arxiv/STYLE-STAGE2.md; scripts in after-grh/scripts/paper1-arxiv/. 32 pp. (main text about 28.6). Hostile check of the two changed proofs and the moves next.

## 2026-12-08 00:02 CET — Paper 1 arXiv edition: stage 2 hostile read applied; final (endorser's-eye) review submitted

after-grh/paper1-arxiv/HOSTILE-READ-STAGE2.md (Fable): HOLDS WITH MINOR POINTS; Lemma 4.6's citation of CGG (5.11)-(5.12) verified from the page images and numerically, Proposition 4.14's step re-derived (7/5 proved; now stated), moves byte-identical; P1, P3 applied, P2 and F1 not (reasons recorded) (87aa40d). Final round with a new angle (Fredrik, 7 Dec): ChatGPT 6 Pro as an established number theorist receiving the endorsement request, memo external-review/openai-review-prompt-paper1-arxiv-endorser.md, PDF at 87aa40d, chat https://chatgpt.com/c/6b173adb-2fb8-83eb-b532-b27620f3649e. No further round unless it finds an actual error.

## 2026-12-08 00:17 CET — Paper 1 arXiv edition: endorser's-eye review: would endorse

external-review/openai-report-paper1-arxiv-endorser.md (ChatGPT 6 Pro, verbatim): would endorse for math.NT; no passage that blocks or seriously weakens the paper; chatty prose no, repetition not materially, uneven level slightly (routine detail mostly in the appendices); the Lean claim checked against Sutherland's page and the Lean community statement. No error found; the review rounds end here, as agreed. The arXiv edition stands at 87aa40d (32 pp.). Next: the endorsement letter to Södergren (draft only), with the arXiv PDF attached, once Fredrik has the endorsement code.

## 2026-12-08 00:32 CET — Endorsement letter to Södergren: Gmail draft

Fredrik started a new math.NT submission; arXiv issued an endorsement code (mail from arXiv of 7 December). Gmail draft (gmail-pse), standalone, with the arXiv edition of paper 1 (87aa40d) attached; text and reasoning in letters/sodergren-endorsement-paper1.md (export-ignored). Fredrik reads and sends.

## 2026-12-08 00:43 CET — Paper 1 version 3 (the arXiv edition): Zenodo draft 24958074 filled; STAGING FREEZE

Fredrik's yes (8 Dec): publish the arXiv edition on Zenodo before the endorsement letter is sent, so that the attached text has a public timestamp and the Lemma 5.8 repair reaches Zenodo. Content commit 2b099f0690bb (PROVENANCE.md, section "Version 3"). Files: cgg-family.pdf (b537855e..., byte-identical to the letter's attachment) and cgg-family.tex (155ac8d8...) from 87aa40d; paper1-provenance.zip (ec4eee81..., 83 files: version 2's 63 and 20 for version 3; the two style reviews written for the endorsement and the endorser-perspective review are left out, since they paraphrase private correspondence). Redaction sweep: only the author's public e-mail. Draft https://zenodo.org/uploads/24958074 (new version, concept 10.5281/zenodo.24908200): version 3, 2026-12-08, description from after-grh/paper1/zenodo-description.md; files read back by md5; preview cgg-family.pdf; public; DOI "No, I need one"; saved. STAGING FREEZE. Fredrik clicks Publish; the letter waits until then.

## 2026-12-08 00:46 CET — Paper 1 version 3 PUBLISHED: doi:10.5281/zenodo.24958074

Fredrik published draft 24958074 (archive decision included, as before). Read back through the API: DOI 10.5281/zenodo.24958074, concept 10.5281/zenodo.24908200; published, public; version 3, 2026-12-08; the record lists versions 3 (latest), 2 and 1. Files by md5 as staged: cgg-family.pdf b537855ed922fe46653c291380c5e9ef (= the letter's attachment), cgg-family.tex 155ac8d8839e8cccfe4f2b7999da6476, paper1-provenance.zip ec4eee818d3a8911f3c15598a9d58b2e; preview cgg-family.pdf. STAGING FREEZE lifted. The endorsement letter can go.

## 2026-12-08 07:42 CET — Citation search: two citations not recorded before

Fredrik asked whether anyone besides the known citers mentions our work. Opus subagent, report after-grh/citations-of-our-work-2026-12-08.md (servers and queries listed there, Hexagon full-text scan of all 873 math.NT records included). New: G. Fabbian, Zenodo 23198632 (7 Oct), Table 2 in Section 1.6 lists the main paper (version 2.4.1) among self-published claims, not used as a premise; C. Kim, Zenodo 24772212/24779863 and Hexagon 2612.00309 (3 Dec), Section 1.1 discusses the short paper version 1 (0.679235 - CE, Proposition 3.1, Remark 1.3(a)). Both passages re-read by the coordinator in the downloaded PDFs. Confirmed unchanged: Hua-Yang arXiv:2608.16034v2 (Section 1 and Acknowledgements), Johns Zenodo 23070760 (Table 1, Section 1.5). No citation index registers a third-party citation. Dated note added to prior-art-recheck-2026-12-07.md (its "nobody cites" was a metadata-only check).

## 2026-12-08 23:23 CET — Lean library re-checked

Fredrik asked for a fresh build. lean/ZetaGap: lake build green (8796 jobs, toolchain v4.33.0-rc2); the only `declaration uses sorry` is FamilyTheorem.lean (the intentional specification); no axiom declarations (the two in Upstream/FromPNTPlus/Tactic/AdditiveCombination.lean sit inside a doc comment). README's count holds: 163 `^theorem`/`^lemma` declarations in the 15 own files (165 counting `private`). No Lean file changed since 9f5015f. Papers 1 and 2 have no Lean component of their own.

## 2026-12-09 21:32 CET — Lean formalization of paper 1: scoping study

Fredrik ("Ja, kör Lean vore väl kul!", 9 Dec) approved a scoping study for formalizing "GRH => Theorem 1.1 of paper 1" and joining it to the Lean GRH proof. Opus subagent, report formalization-scoping-paper1-2026-12-09.md (read-only study, nothing built, no Lean written). Verdict: feasible, about 80k new lines (55k-120k), several months; go with a reduced first target. GRH side: Alpöge's Statements.lean imports only Mathlib and uses DirichletCharacter.LFunction; the usable dependency is the Apache-2.0 rewrite lsernau/grh-lean (Copyright Anthropic PBC, Lean v4.35.0), whose Statements.lean is byte-identical to the archive's (coordinator diffed both; license and NOTICE read). The original archive carries no license. Proposed M1 (1-2 weeks, sorry-free): Theorem 1.1 as a Prop, the GRH bridge, a hypothesis-carrying assembly over a Paper1Inputs structure, the algebraic core (Lemma 7.3, 19/27, Prop. 4.16, Lemmas 4.1/4.2/5.3); M2 the Section 6 zero counts; re-estimate after M2. Main risks: version drift (our Mathlib pin is about 10 weeks behind grh-lean's), Lindelöf under GRH uniform in the conductor and complex Stirling formalized nowhere, grh-lean's global settings (import only in a capstone file; building it runs third-party code: Fredrik's decision). Awaiting Fredrik's go for M1.

## 2026-12-10 16:11 CET — Lean paper 1, milestone M1 built (statement review pending)

Fredrik's go (10 Dec, "Ja, kör M1"). Fable subagent; record lean/ZetaGap/PAPER1-M1.md. New lean/ZetaGap/ZetaGap/Paper1/ (11 files, 1946 lines): grh-lean's four GRH Props copied verbatim (Apache 2.0, Anthropic PBC; NOTICE entry; coordinator checked each def byte-identical to grh-compact/src/Statements.lean); Theorem11 : Prop (DirichletLZerosOnLine -> conclusion, finiteness of zero sets included); the GRH bridge to the paper's three uses; Paper1Inputs (8 named analytic inputs) with theorem11_of_inputs; algebraic core proved (Lemmas 4.1, 4.2, 5.3, 7.3, 7.5 at P_theta giving 19/27 and lambda = 57/64, Prop. 4.16 in a coefficient model). 84 theorems. Coordinator re-ran: lake build green (8808 jobs), the only sorry is FamilyTheorem.lean's, no new sorry/admit/axiom/native_decide, #print axioms on theorem11_of_inputs and propConclusion_of_inputs = [propext, Classical.choice, Quot.sound]. No paper error found. Candidate until the hostile statement-fidelity review of Theorem11 and Paper1Inputs (Fable, next).

## 2026-12-10 16:26 CET — Lean paper 1, M1: hostile statement review applied

lean/ZetaGap/PAPER1-M1-HOSTILE.md (Fable): Theorem11 HOLDS (quantifier order, strip, multiplicity, non-vacuous), GRH bridge HOLDS, algebraic core HOLDS; Paper1Inputs FAILED on tail and count_upper (stated without the zeros-on-line hypothesis, so stronger than the paper's (7.4)/(7.5), which use W~(rho) = W(gamma) >= 0, lines 2199-2202); provenance minor (grh-lean's NOTICE says the statements are Alpöge's, unchanged). Coordinator verified both against the sources and applied: ZerosOnLineMod q added to both fields, hZ passed in Assembly; header and root NOTICE now carry grh-lean's attribution sentence. Build green (8808 jobs), axioms of the capstones unchanged. Minor points recorded, not applied (dead field moments_summable; T and theta ranges of two fields to be narrowed in M2/M3). M1 done; M2 (Section 6 zero counts) is next.

## 2026-12-10 20:59 CET — Lean paper 1, milestone M2 built (statement review pending)

Fredrik's go (10 Dec, "Ja, kör M2"). Fable subagent, 51 minutes; record lean/ZetaGap/PAPER1-M2.md. Seven new files (1,552 lines, 72 theorems): tail_holds and count_upper_holds prove the Paper1Inputs fields tail and count_upper from a new Section6Inputs structure with two fields, win_sum and wout_sum (the first clauses of Corollary 6.3(a),(b), lines 1969-1978, stated under ZerosOnLineMod q); weight_pos, Lemma 2.3(b), w <= W_out off [-T,T], and the mass clauses of Corollary 6.3 proved. Paper1InputsRest (5 fields) and theorem11_of_rest : Section6Inputs -> Paper1InputsRest -> Theorem11 added; Paper1Inputs and theorem11_of_inputs unchanged. Trust boundary now 7 named fields (was 8). The analytic core of Section 6 (explicit formula, Prop. 6.1, 6.2) is not formalized: it sits in win_sum/wout_sum. Coordinator re-ran: lake build green (8815 jobs), only FamilyTheorem.lean's sorry, no new sorry/admit/axiom/native_decide, #print axioms theorem11_of_rest, tail_holds, count_upper_holds = [propext, Classical.choice, Quot.sound]. No paper error found. Candidate until the hostile statement review of Section6Inputs and the Section 6 definitions.

## 2026-12-10 21:09 CET — Lean paper 1, M2: hostile statement review

lean/ZetaGap/PAPER1-M2-HOSTILE.md (Fable): Section6Inputs HOLDS (win_sum, wout_sum checked clause by clause against Cor. 6.3(a),(b) and Prop. 6.1; b' = 1 legitimate as W_out is defined without b'; jointly satisfiable, so theorem11_of_rest is not vacuous); definitions HOLD WITH MINOR POINTS; Rest/theorem11_of_rest HOLD; record minor. Three documentation fixes applied (stale field name, range of the definitions, a remark's hypothesis); no Lean statement changed; build green. M2 done. Trust boundary: Section6Inputs (2 fields) + Paper1InputsRest (5 fields).

## 2026-12-10 22:44 CET — Lean paper 1, milestone M2b built (statement review pending)

Fredrik's go (10 Dec, "Kör!"). Fable subagent, about 95 minutes (build-green with both fields after 77); record lean/ZetaGap/PAPER1-M2b.md. Eight new files (2,619 lines, 111 theorems, 9 definitions): win_sum_holds and wout_sum_holds prove the two Section6Inputs fields with exactly their types; section6Inputs_of_EF : ExplicitFormulaInputs -> Section6Inputs; theorem11_of_rest6 : ExplicitFormulaInputs -> Paper1InputsRest -> Theorem11. Proved along the way: Lemma 5.2(c) first inequality with the constant 6 (from the vendored digamma facts), (H) and (H') for W_in and W_out (entire extension, Gaussian Fourier transform, Fubini), the two Lambda-sums of Prop. 6.2 for h = 0, the family average with orthogonality, and the W_in/W_out main-term estimates. New input field: ExplicitFormulaInputs.explicit_formula = Proposition 6.1 (lines 1881-1891, Appendix B; Hughes-Rudnick (2.1), cf. Iwaniec-Kowalski Thm 5.12), stated with the paper's hypotheses. Trust boundary now 1 + 5 = 6 fields (was 7); the remaining Section 6 debt is a textbook theorem rather than the paper's own corollary. Coordinator re-ran: lake build green (8823 jobs), no sorry/admit/axiom/native_decide in Paper1/, #print axioms theorem11_of_rest6, win_sum_holds, wout_sum_holds, section6Inputs_of_EF = [propext, Classical.choice, Quot.sound]. No paper error found (two remarks on constants recorded in the record). Candidate until the hostile statement review of ExplicitFormulaInputs and the new definitions.

## 2026-12-10 22:56 CET — Lean paper 1, M2b: hostile statement review

lean/ZetaGap/PAPER1-M2b-HOSTILE.md (Fable): explicit_formula HOLDS WITH MINOR POINTS (clause by clause against Prop. 6.1; parenthesisation of the integral and the tsums checked with pp.parens); truth HOLDS (formula re-derived independently from the completed L-function: contour, reflection, archimedean term as l_kappa, Fourier normalisation, summability from (H); integrability of the archimedean integrand from Lemma 5.2(c), so the Bochner integral is not junk; q prime essential and present); not stronger than the source and strictly more elementary than Cor. 6.3 HOLDS; the eight new definitions HOLD WITH MINOR POINTS; types of win_sum_holds/wout_sum_holds identical to the Section6Inputs fields, no existing .lean file changed since 1458968; satisfiable; axioms of theorem11_of_rest6 standard. No FAIL. Three stale line references (documentation only) verified against the paper and applied (ExplicitFormula.lean header and l_kappa docstring, PAPER1-M2b.md). Build green. M2b done. Trust boundary: ExplicitFormulaInputs (1 field, Prop. 6.1) + Paper1InputsRest (5 fields). Not checked by the reviewer: Hughes-Rudnick and Iwaniec-Kowalski were compared from memory, not downloaded.

## 2026-12-11 00:26 CET — Lean paper 1, milestone M3a built (statement review pending)

Fredrik's go (10 Dec, "Ja, kör!"). Fable subagent, 71 minutes; record lean/ZetaGap/PAPER1-M3a.md. Seven new files (2,140 lines, 121 theorems, 33 definitions). Closed: the Paper1InputsRest fields weight_le (Lemma 2.3(c), explicit c_2 = 600) and mw_asymp (Lemma 2.3(d)) as theorems with exactly the field types; Paper1InputsRest3 (moments_summable, moments, simple_form, byte-identical to Rest.lean, coordinator diffed) and theorem11_of_rest3 : ExplicitFormulaInputs -> Paper1InputsRest3 -> Theorem11. Trust boundary now 1 + 3 = 4 fields (was 6). Also proved: Lemma 2.3(b) first clause, (d) first clause, (f) both clauses with explicit constants; w entire and even and the symmetries of w~; X(1-s, chi-bar) from Mathlib's completedLFunction_one_sub (q prime gives primitivity), X(s)X(1-s) = 1, -X'/X = l_kappa, (eq:FEdiff), Lemma 2.1; the residue theorem for G_1 and G_2 on finite rectangles (rect_identity_G1/G2). Not reached: Lemma 2.3(e) (definitions only) and the limit U -> infinity of Proposition 2.4, which needs L'/L partial fractions (Davenport ch. 16), growth on horizontal segments and the identification of the line integrals; ContourIdentityProp is stated as a def and consumed by nothing. No new input field. Coordinator re-ran: lake build green (8830 jobs), no sorry/admit/axiom/native_decide in Paper1/, #print axioms theorem11_of_rest3, weight_le_holds, mw_asymp_holds = [propext, Classical.choice, Quot.sound]. No paper error found. Pace about 36 lines/minute proving; agent's re-estimate for M3-M6 35,000-55,000 lines (15-25 sessions), binding inputs L'/L partial fractions, |Gamma| in strips, Borel-Caratheodory. Candidate until the hostile statement review.

## 2026-12-11 00:43 CET — Lean paper 1, M3a: hostile statement review

lean/ZetaGap/PAPER1-M3a-HOSTILE.md (Fable): no FAIL; overall HOLDS WITH MINOR POINTS. Capstone theorem11_of_rest3 HOLDS (three fields byte-identical to Rest.lean, weight_le_holds and mw_asymp_holds print identical to the field types, no existing statement changed since 709c190); Xbar agrees with (eq:X) in both parities (hand derivation from Mathlib's root number and the Gamma_R reflection lemmas); ell HOLDS; the Gamma hypotheses are necessary and discharged at every use; Admissible with c_2 = 600 is stronger than the paper's (about 29.3), so the theorems under it are weaker, and nothing in the capstone uses it; ContourIdentityProp matches Prop. 2.4 but asserts no summability/integrability (unconsumed; to be added if promoted); rect_identity_G1/G2 orientation and sign HOLD; axioms standard. Applied after checking against the paper: line references D1-D5 and the Admissible docstring (A1). D6 (cosmetic off-by-one proof references) not applied. Build green. M3a done. Trust boundary: ExplicitFormulaInputs (1) + Paper1InputsRest3 (3).

## 2026-12-11 12:14 CET — Apache 2.0 license text added

Fredrik asked whether borrowed code requires a license check; the coordinator found that the repository names Apache 2.0 for the vendored Zeta23/PrimeNumberTheoremAnd files and the grh-lean statements (file headers and NOTICE) but did not include a copy of the license text, which section 4(a) of the license requires on redistribution (the Zenodo snapshots of the main paper contain the repository). Fredrik approved adding it ("Ja, lägg in licenstexten", 11 Dec). LICENSES/Apache-2.0.txt is the unmodified standard text (copied from the Mathlib package's LICENSE, 201 lines, md5 e3fc50a88d0a364313df4b21ef20c29e, the md5 of the official LICENSE-2.0.txt); NOTICE now points to it. Open for Fredrik (at repository publication): a license for the project's own code and text, which currently carries none.

## 2026-12-11 12:41 CET — Lean paper 1, milestone M3b built: the explicit formula proved (statement review pending)

Fredrik's go (11 Dec, "Ja, kör M3b!"). Fable subagent, about 130 minutes (100 proving; paused while the laptop slept); record lean/ZetaGap/PAPER1-M3b.md. Ten new files (3,250 lines, 152 theorems, 20 definitions). Goal 1 (Davenport ch. 16, lines 433-436) proved, no input field: Landau's lemma on discs from the vendored PNT+ Blaschke/Borel-Caratheodory material (landau_logDeriv), the partial-fraction bound for L'/L and the local zero count for primitive chi (logDeriv_partial_fractions, sum_mult_nearZeros_le), a digamma bound and |l_kappa| on the strip, and the good-heights lemma (exists_good_height). Goal 2: explicit_formula_holds has exactly the type of ExplicitFormulaInputs.explicit_formula (Appendix B route with the rectangle -1/2 <= Re s <= 3/2 and the Fourier line Im tau = -1, documented differences from the paper), giving explicitFormulaInputs_holds and theorem11_of_rest3' : Paper1InputsRest3 -> Theorem11. Trust boundary now the 3 fields of Paper1InputsRest3 (moments_summable, moments, simple_form); ExplicitFormulaInputs is discharged. Goal 3 (limit in Prop. 2.4) not attempted. Coordinator re-ran: lake build green (8840 jobs), no sorry/admit/axiom/native_decide in Paper1/, #print axioms theorem11_of_rest3' and explicitFormulaInputs_holds = [propext, Classical.choice, Quot.sound], the anonymous constructor <explicit_formula_holds> elaborates as ExplicitFormulaInputs; only ZetaGap/Paper1.lean changed among existing files. No paper error found. Pace about 32 lines/minute; re-estimate for M3-M6 27,000-42,000 lines (11-17 sessions). Candidate until the hostile statement review.

## 2026-12-11 13:12 CET — Lean paper 1, M3b: hostile statement review

lean/ZetaGap/PAPER1-M3b-HOSTILE.md (Fable): no FAIL; overall HOLDS WITH MINOR POINTS. Capstone HOLDS (explicit_formula_holds has exactly the field's type; theorem11_of_rest3' = theorem11_of_rest3 explicitFormulaInputs_holds; no shadowed definitions; ExplicitFormula.lean unchanged). Goal-1 statements HOLD (Landau's lemma, L'/L partial fractions over a disc of zeros, which is a valid decomposition and suffices for the contour arguments; good heights with an absolute constant); junk values guarded; documented differences harmless; no correction to the paper needed. Applied after checking against the paper: stale Appendix B and Section 2 line references in seven files and the record, and two wording fixes in the record (the disc vs the paper's set; Lambda_sym = pi^{-kappa/2} Xi). Taste points A1, A2, A4 not applied. Build green. M3b done. Trust boundary: Paper1InputsRest3 (3 fields).

## 2026-12-12 00:00 CET — Lean paper 1, milestone M3c built: trust boundary is Theorem 7.2 alone (statement review pending)

Fredrik's go (11 Dec, "Ja, självklart kör vi vidare!"; that night he asked Claude to continue the following steps on its own while he sleeps). Fable subagent, about 58 minutes of proving (two network outages on the train counted as pauses); record lean/ZetaGap/PAPER1-M3c.md. Seven new files (1,188 lines, 64 theorems). simple_form_holds proves Lemma 7.3 with exactly the field type (indicator identities; Schwarz reflection for L'M at zeros on the line; L'(rho) = 0 at multiple zeros; summability from a strip bound for w, a bound for L' on the line by Cauchy's estimate and the vendored growth bound, and M3b's zero-sum lemma). moments_summable_holds proves lines 371-376 with exactly the field type (crude Gamma bounds from the integral and the reflection formula; L = Xbar L(1-z, chi-bar) gives exponential bounds for L and L' on the strip, absorbed by the Gaussian weight). New structure MomentsInput with the single field moments, byte-identical to Rest3.lean's (coordinator diffed), and theorem11_of_moments : MomentsInput -> Theorem11. No field weakened. Coordinator re-ran: lake build green (8847 jobs), no sorry/admit/axiom/native_decide, #print axioms theorem11_of_moments = [propext, Classical.choice, Quot.sound], <moments_summable_holds, H.moments, simple_form_holds> elaborates as Paper1InputsRest3. No paper error (a citation nit on lines 371-376 recorded). Milestone plan for Theorem 7.2 in the record: M4a Prop. 2.4 limit, M4b Section 3, M5 Section 5, M6a-c Section 4, M7 assembly; 25,000-37,000 lines. Candidate until the hostile statement review.

## 2026-12-12 00:17 CET — Lean paper 1, M3c: hostile statement review

lean/ZetaGap/PAPER1-M3c-HOSTILE.md (Fable): no FAIL. theorem11_of_moments HOLDS; MomentsInput.moments is byte-identical to Paper1InputsRest3.moments and Paper1Inputs.moments, and the reviewer re-read it clause by clause against Theorem 7.2 (lines 2070-2086) without finding over-strength; the auxiliary Gamma, conjugation, derivative and strip bounds HOLD, including at Mathlib's junk values. Correction: the M3c entry above mentions "a citation nit on lines 371-376"; there is none (line 372 bounds w~(rho) off the line by Lemma 2.3(a)); the record's Findings bullet is corrected in place. Line references for Lemma 7.3's proof fixed. M3c done. Trust boundary of Theorem 1.1 in Lean: MomentsInput (1 field, Theorem 7.2).

## 2026-12-12 01:06 CET — Lean paper 1, milestone M4a built: Proposition 2.4 proved (statement review pending)

Run on Fredrik's instruction of 11 Dec night to continue the following steps unattended. Fable subagent, about 45 minutes of proving; record lean/ZetaGap/PAPER1-M4a.md. Five new files (2,073 lines, 93 theorems, 11 definitions). contour_identity_holds : ContourIdentityProp proves the M3a statement of Proposition 2.4 unchanged (ContourStatement.lean untouched); contour_identity_strong : ContourIdentityStrong adds the M3a review's point C1 (summability of S1w, S2w and integrability of the integrands of R_1, I_1(chi-bar), I_2, M_1, M_2) and settles C2 (no constraint on theta, P needed). Route as planned in the M3c record: strip bounds for L, L', l_kappa, X(1-s, chi-bar) and M; Gaussian majorant; horizontal segments to 0 at good heights; reflection s -> 1-s from (eq:FEdiff); I_2(chi-bar) = conj I_2(chi); regularisation of H at s = 1 (dslope) and the shift to Re s = 1/2. The paper's hypotheses sigma <= 1, T > 0, y < q are not used. No new field; the trust boundary of Theorem 1.1 is unchanged (MomentsInput). Coordinator re-ran: lake build green (8852 jobs), no sorry/admit/axiom/native_decide, #print axioms contour_identity_holds, contour_identity_strong, theorem11_of_moments = [propext, Classical.choice, Quot.sound], ContourIdentityProp is inhabited by contour_identity_holds. No paper error. Plan for M4b-M7: 22,000-33,000 lines, 9-13 sessions; M4b (Section 3) next. Candidate until the hostile statement review.

## 2026-12-12 01:19 CET — Lean paper 1, M4a: hostile statement review

lean/ZetaGap/PAPER1-M4a-HOSTILE.md (Fable, in a separate worktree while M4b runs): no FAIL, overall HOLDS. Proposition 2.4 as proved matches the paper (lines 395-402, definitions at 366-393) and is what Section 7 consumes; the dropped hypotheses (sigma <= 1, T > 0, y < q) are truth-preserving; junk values guarded. The record's Findings bullet misquoted the paper at lines 437-440 (corrected in place: the paper's sentence "bounded by polynomials in q and |t|+2" fails literally at s = 0, 1 for even chi, harmlessly). Deferred until M4b finishes, to avoid touching files it builds on: two off-by-one line references in docstrings (StripBounds, ContourProof, ContourLines). M4a done.

## 2026-12-12 02:15 CET — Lean paper 1, milestone M4b built: Section 3, first part (statement review pending)

Unattended continuation (Fredrik's instruction of 11 Dec night). Fable subagent, 52 minutes of proving; record lean/ZetaGap/PAPER1-M4b.md. Seven new files (2,435 lines, 114 theorems, 16 definitions). Proved: Lemma 3.1 with the paper's constants (Euler's limit formula, reflection), Lemma 2.3(a) clauses 2-3, the kernel definitions and Lemma 3.2 with explicit constants, Theorem 3.5(i), a reusable complex Euler integral, Proposition 3.3 (What_eq_barnes, the Barnes representation, with absolute convergence) and its corollary Whatsum_one (W-hat(1) = m(w), used by Theorem 4.12), Theorem 3.5(ii) for |t| <= 1, Lemma 3.6(a) with the constant 7/2 instead of the paper's 1 (weaker, from the vendored digamma Stirling; no complex Stirling campaign was needed), and (eq:W1u). Left in Section 3 (with routes in the record): Lemma 2.3(e), Proposition 3.4, Theorem 3.5(ii) for |t| >= 1 and (iii), Lemma 3.6(b), the bounds of Proposition 3.7; estimate 4,300-6,700 lines, two sessions (M4c, M4d). No new field; trust boundary unchanged. Coordinator re-ran: lake build green (8859 jobs), no sorry/admit/axiom/native_decide, #print axioms What_eq_barnes, Whatsum_one, theorem11_of_moments = [propext, Classical.choice, Quot.sound]. Also applied the deferred M4a documentation fixes (line 439 in StripBounds.lean; lines 392-393 in ContourProof.lean, ContourLines.lean and the M4a record). No paper error. Candidate until the hostile statement review.

## 2026-12-12 02:30 CET — Lean paper 1, M4b: hostile statement review

lean/ZetaGap/PAPER1-M4b-HOSTILE.md (Fable, separate worktree): no FAIL, overall HOLDS WITH MINOR POINTS. Section 3 definitions match the paper; Proposition 3.3 (range, orientation, factors, absolute convergence), Whatsum_one and the other theorems are the paper's statements or stronger; Lemma 3.6(a) with 7/2 suffices for its two uses. Record corrected (commit scope; the remark on Lemma 2.3(a) clause 3). Deferred until M4c finishes: the table of shifted Section 3 line references (record and six docstrings). M4b done.

## 2026-12-12 03:22 CET — Lean paper 1, milestone M4c built: Section 3 continued (statement review pending)

Unattended continuation. Fable subagent, about 60 minutes of proving; record lean/ZetaGap/PAPER1-M4c.md. Six new files (2,553 lines, 157 theorems, 21 definitions). Proved: Lemma 3.6(b) with explicit constant 216 (norm_rhoG_le); the bounds of Proposition 3.7 including the Cauchy estimates for the derivatives of W-hat at 1 in the form Theorem 4.12 consumes (all Section 3 inputs of Theorem 4.12 are now formalised); Lemma 2.3(e), the identity for w-hat and the bounds for its first three derivatives with D_sigma; Proposition 3.4 (a) and (b). Left in Section 3: Theorem 3.5(ii) for |t| >= 1 with the constant K <= q^{7/omega^2}, and Theorem 3.5(iii); M4d, one session. No new field. Coordinator re-ran: lake build green (8865 jobs), no sorry/admit/axiom/native_decide, #print axioms on the six main theorems and theorem11_of_moments = [propext, Classical.choice, Quot.sound]. No paper error. Candidate until the hostile statement review.

## 2026-12-12 03:36 CET — Lean paper 1, M4c: hostile statement review

lean/ZetaGap/PAPER1-M4c-HOSTILE.md (Fable, separate worktree): no FAIL, overall HOLDS WITH MINOR POINTS. Lemma 3.6(b), the Proposition 3.7 bounds (Theorem 4.12's inequality verbatim), Lemma 2.3(e) and Proposition 3.4 match the paper; sign conventions and branches checked; junk values guarded; no correction to the paper. Deferred until M4d finishes: the recounted line-reference table (M4c-D1, same drift as M4b-D1) and one header sentence in KernelReal.lean. M4c done.

## 2026-12-12 04:33 CET — Lean paper 1, milestone M4d built: Section 3 complete (statement review pending)

Unattended continuation. Fable subagent, about 47 minutes of proving; record lean/ZetaGap/PAPER1-M4d.md. Step 0: the M4b-D1 table of shifted line references applied to six M4b docstrings and PAPER1-M4b.md after re-verifying every row against the paper (five rows corrected relative to the review's table; comments only, no statement touched). Six new files (2,074 lines, 96 theorems): the phi_j and integration by parts of Proposition 3.4(b)'s integrals, analytic continuation to 0 < Re z < 4, Theorem 3.5(ii) for |t| >= 1 with explicit constant (What_large_t_bound) and assembled for all t (What_bound, with the explicit K), K <= q^{7/omega^2} (Kcal_le_q_rpow, with weaker hypotheses than the paper's), and Theorem 3.5(iii) (W_eq_lineInt, Wsum_eq_lineInt, absolute convergence). Every Section 3 consumer in the paper now has its input in Lean. No new field. Coordinator re-ran: lake build green (8871 jobs), no sorry/admit/axiom/native_decide, #print axioms What_bound, What_large_t_bound, Kcal_le_q_rpow, W_eq_lineInt, Wsum_eq_lineInt, theorem11_of_moments = [propext, Classical.choice, Quot.sound]. No paper error. Next per the plan: M5a (Section 5 first part) and M6a (Section 4 first part), which can run in parallel. Candidate until the hostile statement review.

## 2026-12-12 04:47 CET — Lean paper 1, M4d: hostile statement review

lean/ZetaGap/PAPER1-M4d-HOSTILE.md (Fable, separate worktree): no FAIL, overall HOLDS WITH MINOR POINTS. Step 0 comment-only (verified mechanically); Theorem 3.5(ii), K <= q^{7/omega^2} and Theorem 3.5(iii) match the paper, with consumer tests for Section 7 and Propositions 4.7, 4.9 passing in scratch. Record corrected (the integral of D_sigma; how e^{c/sigma^2} = q^{c/omega^2} is obtained). Two comment-only points deferred while M6a works in the main tree. M4d done; Section 3 complete and reviewed.

## 2026-12-12 05:29 CET — Fable usage limit reached; M6a partly committed, M5a left in its worktree

At about 05:27 both running provers (M6a in the main tree, M5a in a separate worktree) stopped with "You've reached your Fable limit" (HTTP 429). Standing rule: Lean proving and hostile verification use Fable, so the unattended campaign stops here; buying credits or changing the model is Fredrik's decision. Salvaged: M6a's six finished files (S4FunctionalEq, S4Exact, S4ExactSum, S4Coef, S4CoefSums, S4CoefTail; 1,695 lines: (eq:X) in Gauss-sum form, Proposition prop:exact with exact_formula, Lemma lem:coef with explicit constants) and its comment-only Step 0 on the M4c files (verified comment-only by script). Coordinator re-ran: lake build green (8877 jobs), no sorry/admit/axiom/native_decide, axioms standard for 85 of 87 names (two unresolved by the scratch grep). Record lean/ZetaGap/PAPER1-M6a.md written by the coordinator. Not committed: S4Eprime.lean (prop:Eprime, three errors, not imported). M5a: seven files S5AFE, S5Defs, S5GBound, S5Orth, S5PoleShift, S5Stirling, S5XiBound in the worktree scratchpad/wt-m5a at e13545b, no record; not verified or merged. Statement reviews of M6a and M5a pending. Trust boundary unchanged (MomentsInput).

## 2026-12-12 07:35 CET — Lean proving resumes on Opus (Fredrik's decision)

Fredrik chose (12 Dec, morning) to continue the Lean campaign with Opus provers while the Fable limit lasts. The standing rule is amended for this period only: Opus writes Lean proofs; the Lean kernel checks every proof regardless of author, so the open risk is in the statements, not the proofs. Hostile statement reviews stay Fable and are queued until the limit resets; until then every Opus milestone is a candidate. Two Opus provers start in parallel: M6a completion (prop:Eprime, lem:B, lem:C) in the main tree, and M5a verification and completion in the worktree scratchpad/wt-m5a.

## 2026-12-12 07:45 CET — Lean paper 1, M6a completed on Opus (statement review pending)

Opus subagent, about 8.5 minutes; record lean/ZetaGap/PAPER1-M6a-completion.md. S4Eprime.lean finished (468 lines, 19 theorems): Proposition prop:Eprime as Eprime_le for any coefficient with |a(n)| <= B tau_3(n) log^3 n, with an explicit constant, and Eprime_a1_le, Eprime_a2_le; the inner series of E' is proved summable, so the tsum is not Lean's junk 0. Of the three errors left by the Fable session, one was mathematical: a step claimed an equality where only an inequality holds (via e^{1/sigma^2} >= 1, which the paper uses tacitly at lines 840-843); the stated bound was unchanged. S4BC.lean (136 lines, 7 theorems): Lemmas lem:B and lem:C restated in the paper's terms. They were already proved at M1 (CharacterSums.lean) and used by S4ExactSum, which the M4d plan missed. Umbrella imports both. Coordinator re-ran: lake build green (8879 jobs), no sorry/admit/native_decide/axiom, #print axioms on all 26 new theorems and theorem11_of_moments = [propext, Classical.choice, Quot.sound]. Eprime_le matches the paper's statement (lines 833-835) with the explicit hypotheses q >= 3 and Admissible. No paper error. Left for M6b: I(chi) = I_nu(chi) for a = a_nu (line 806), (eq:split) and (eq:Main) via Lemma lem:delta. Opus-proved: candidate until the Fable hostile statement review (queued with the six earlier M6a files).

## 2026-12-12 08:22 CET — Lean paper 1, M5a, M5b (partial), M6b (partial) on Opus (statement reviews pending)

Three Opus provers; records lean/ZetaGap/PAPER1-M5a.md, PAPER1-M5b.md, PAPER1-M6b.md. Sections 5 ran in the worktree scratchpad/wt-m5a on branch lean-m5a (rebased by hand onto 7e68fc6 first), merged into main here; the only conflict was the umbrella, where both sides appended.
- M5a (completion of the Fable start; nine files, 3,020 lines, 121 theorems): the Section 5 definitions (Xi as the entire function pi^{kappa/2} Lambda_sym, equal to gamma_kappa L off the poles of Gamma, to avoid a junk zero), Lemma lem:stirling (a), (b) and its last clause, Lemma lem:orth, Proposition prop:afe with absolute summability of both double series. One inherited file (S5GBound) needed proof repairs, no statement change; two names clashing with M4c renamed.
- M5b (partial; five files, 1,091 lines, 44 theorems): ZetaRH.lean, structure ZetaRHBounds, Lemma lem:zetaRH (lines 1082-1100, Titchmarsh 14.2) as a hypothesis, section-neutral for Sections 4 and 5; Lemma lem:G; the Perron integral and the Mellin form of b(h) inside the proof of lem:Ssum. Finding (verified by the coordinator): the arXiv edition cites nothing from AF26; RH enters Sections 4 and 5 only through lem:zetaRH. ZetaRHBounds is not yet a field of MomentsInput; it will become an explicit hypothesis of Theorem 7.2's proof (and so part of the trust boundary) unless proved from RH. Left: lem:Ssum (double Mellin form, Euler product, line shifts, residues of order j+1), thm:twisted, lem:Mstar, lem:trivial, thm:cont.
- M6b (partial; five files, 1,612 lines, 60 theorems): I = I_nu (line 805), (eq:Main), (eq:split), Lemma lem:delta proved from scratch where the paper cites CGG (5.6)-(5.13), (eq:decomp), and the first display of the proof of prop:nonprincipal (the first consumer of W_eq_lineInt). Left for M6c: thm:mollsum, lem:lindelof (Titchmarsh 14.2, to be carried as a hypothesis), prop:Anu, the rest of prop:nonprincipal, and the M6c items of the plan.
Coordinator re-ran on each part and on the merged tree: lake build green (8898 jobs), no sorry/admit/native_decide/axiom in Paper1, #print axioms on all new theorems standard (subsets for GCond_comm, Kn_pos) and theorem11_of_moments = [propext, Classical.choice, Quot.sound]. No paper error. Paper1 now 29,845 lines, about 1,400 theorems. Opus-proved: candidates until the Fable hostile statement reviews (queued: M6a six files plus completion, M5a, M5b, M6b).

## 2026-12-12 09:01 CET — Lean paper 1, M6c (partial) on Opus (statement review pending)

Opus prover with three Opus helpers (statements fixed by the prover in advance, proved verbatim, integrated by the prover); record lean/ZetaGap/PAPER1-M6c.md. Eight files, 3,020 lines, 133 theorems. Proved: Lemma lem:lindelof from a hypothesis structure LindelofBounds (one field: the Titchmarsh 14.2 bound |L(s,psi)|^{+-1} <= C (K(|t|+3))^eps for sigma >= 1/2 + eps, for non-trivial psi mod K >= 2 whose L-function has no zero on Re s > 1/2; the derivative and L'/L clauses are derived by Cauchy's estimate); Theorem thm:mollsum; Proposition prop:Anu with (eq:shift); Proposition prop:nonprincipal (|E_nu| <= C K y^{1+13 eps} q^{1/2+7 eps}, and the paper's form for every eta > 0). Also |tau(psi-bar)| = sqrt K for primitive psi of any modulus (Mathlib has prime moduli only). The hypothesis "1/L holomorphic on Re u > 1/2" of thm:mollsum is stated through a holomorphic Hinv equal to 1/L on Re u > 1, to avoid the junk value (zeta(1))^{-1}. Coordinator re-ran: lake build green (8906 jobs), no sorry/admit/native_decide/axiom, #print axioms on all 133 new theorems and theorem11_of_moments standard (one subset). No paper error. Coordinator's note for the review: LindelofBounds quantifies uniformly over imprimitive psi as well; the Euler factors at p | K are bounded above and below by c^{omega(K)} << K^eps, so it should be true, but the hostile review must check it, since a false hypothesis would make the dependent theorems vacuous. Left in Section 4: lem:Dnu, prop:reduction, prop:euler, lem:scaling, prop:Q, thm:principal (lines 1071-1447).

## 2026-12-12 09:37 CET — Lean paper 1, M5c and M6d (partial) on Opus, merged (statement reviews pending)

Records lean/ZetaGap/PAPER1-M5c.md, PAPER1-M6d.md.
- M5c (worktree branch lean-m5a; seven files, 2,302 lines, 71 theorems): Lemma lem:Ssum(b) from ZetaRHBounds, by a common-divisor decomposition and single Mellin integrals instead of the paper's double Mellin integral and Euler product (statement unchanged); the trivial bound |S| << L^3 (line 1803, no RH); for Theorem thm:twisted, the shift of D_kappa and D*_kappa, the cancellation of the residues and D_kappa + X_kappa D*_kappa = M_kappa + O(q^{-1/4} y^eps) for alpha + beta != 0. The convexity bound of line 1722 was not needed (the Gaussian absorbs polynomial growth); no new hypothesis.
- M6d (main tree, Opus prover with Opus helpers; eleven files, 3,257 lines, 122 theorems): Lemma lem:Dnu (closed forms, holomorphy, poles, bound), (eq:Main2), Proposition prop:reduction, Proposition prop:Q for every admissible P with the Theorem 7.2 coefficient identity, and the Taylor step of thm:principal; residues as circle integrals (resCirc) with a line shift across poles of finite order. Only hypothesis: ZetaRHBounds. Left in Section 4: prop:euler, (eq:D1int), (eq:D2int), lem:scaling (needs the convexity bound for zeta on Re s >= 0.85, an unconditional fact, to be proved or carried as a hypothesis), the thm:principal assembly.
Merge: lean-m5a merged into main without textual conflict; the build then failed on one name clash (zetaInv in both S5ZetaInv and S4DnuBound, different definitions, both equal to 1/zeta off s = 1 and 0 at s = 1). The S4 one was renamed zetaInvReg (one file and the M6d record; no statement changed in meaning). Coordinator re-ran on each part and on the merged tree: lake build green (8924 jobs), no sorry/admit/native_decide/axiom in Paper1, #print axioms on all new theorems standard and theorem11_of_moments = [propext, Classical.choice, Quot.sound]. No paper error. Paper1 now 38,424 lines, 1,729 theorem/lemma declarations. Opus-proved: candidates until the Fable hostile statement reviews.

## 2026-12-12 10:22 CET — Lean paper 1, M5d and M6e (partial) on Opus, merged (statement reviews pending)

Records lean/ZetaGap/PAPER1-M5d.md, PAPER1-M6e.md. Both provers used Opus helpers on statements they fixed in advance.
- M5d (worktree branch lean-m5a; ten files, about 3,000 lines): Theorem thm:twisted, items (i)-(v), from ZetaRHBounds only. M_kappa is the explicit function MkExt, (D_kappa - R_kappa) + X_kappa (D*_kappa - R*_kappa), proved jointly holomorphic on the polydisc and equal to the paper's formula for alpha + beta != 0, so no junk value riemannZeta 1 enters and the paper's continuity step is not needed. Lemma lem:trivial for |t| <= q and L >= 24 only. Deviation: the restored diagonal terms are bounded by y^2/q instead of y/q, sufficient for theta <= 1/2.
- M6e (main tree; nine files, 3,482 lines, 182 theorems): Proposition prop:euler in full (the Euler product of G_f, the local bounds on the region R, A^(nu) absolutely convergent, bounded uniformly in q and holomorphic in each variable; joint analyticity is not stated, for lack of Osgood's lemma in Mathlib); an unconditional bound |zeta(s)| << (|t|+3)^{1-sigma_0} that replaces the convexity bound at line 1328; (eq:H) and the iterated residues giving L^{nu+1-i} Q_nu^{(i)}; Theorem thm:principal, conditional on ScalingConclusion theta P, the conclusion of Lemma lem:scaling stated as a Prop. ScalingConclusion is a scaffold, not a literature input: it must be proved (from ZetaRHBounds) before M7 can make Theorem 7.2 rest on RH inputs only. Left in Section 4: (eq:D1int), (eq:D2int), the proof of lem:scaling.
Merge: lean-m5a (already containing main up to M6d) merged into main without conflict. Coordinator re-ran on each part and on the merged tree: lake build green (8943 jobs), no sorry/admit/native_decide/axiom in Paper1, #print axioms on all new public theorems standard (two subsets) and theorem11_of_moments = [propext, Classical.choice, Quot.sound]. No paper error. Paper1 now 44,906 lines, 2,003 theorem/lemma declarations. Opus-proved: candidates until the Fable hostile statement reviews.

## 2026-12-12 11:45 CET — Lean paper 1, M5e and M6f on Opus: Sections 4 and 5 complete, merged (statement reviews pending)

Records lean/ZetaGap/PAPER1-M5e.md, PAPER1-M6f.md. Both provers used Opus helpers on statements they fixed in advance.
- M5e (worktree branch lean-m5a; 22 files, about 7,400 lines, 257 public theorems): Lemma lem:trivial in full (for |t| > q unconditionally, with partial summation for Mathlib's LFunction, and for every prime q), Lemma lem:Ssum(a) (by a route that crosses only the poles z = 0, w = 0; the paper's double residue is not formed; statement unchanged), Lemma lem:Mstar (circles of radius 1/2 and threshold 1/4 instead of 1 and 1/2, to stay inside the polydisc where MkExt is proved holomorphic), Theorem thm:cont. Section 5 is complete; its only hypothesis is ZetaRHBounds.
- M6f (main tree; 19 files, 8,615 lines, 213 public theorems): (eq:D1int), (eq:D2int) after analytic continuation, Lemma lem:scaling for nu = 1, 2, and scalingConclusion_holds : ZetaRHBounds -> 0 < theta -> P(0) = 0 -> ScalingConclusion theta P, which discharges the M6e scaffold; thmPrincipal_RH is Theorem thm:principal from ZetaRHBounds alone. Section 4 is complete; its hypotheses are ZetaRHBounds and, for prop:nonprincipal, LindelofBounds. Finding (not an error): at lines 1336-1346 the bound O(q L^{2-i}) for the residue at w = -w' needs the gain |1/zeta(s)| << |x|; the proof confirms it.
Merge: lean-m5a merged into main without conflict. Coordinator re-ran on each part and on the merged tree: lake build green (8984 jobs), no sorry/admit/native_decide/axiom in Paper1, #print axioms on all new public theorems and theorem11_of_moments = [propext, Classical.choice, Quot.sound]. No paper error. Paper1 now 187 files, 60,878 lines, 2,552 theorem/lemma declarations. Next: M7 (the Theorem 7.2 assembly, running in the worktree). Opus-proved: candidates until the Fable hostile statement reviews.

## 2026-12-12 11:48 CET — Blind Opus/Fable comparison of the hostile statement reviews (Fredrik's decision)

Fredrik decided (12 Dec) that the hostile statement reviews the rule assigns to Fable are run now with Opus, sealed, and repeated with Fable when the Fable limit resets (Monday 14 Dec), on the same commit with the same prompt; then the two are compared, as a test of the models. Protocol, groups and the exact prompt: lean/ZetaGap/REVIEW-COMPARISON-PROTOCOL.md. Target commit ad8a89d, frozen in the worktree scratchpad/wt-review (own copy of .lake, build green, 8984 jobs). Five Opus reviewers started (groups A: M6a, M6b; B: M6c, M6d; C: M6e, M6f; D: M5a-M5c; E: M5d, M5e); M7 follows as group F. Outputs go to /Users/pruzze/Dev/zeta-sealed-reviews/opus-2026-12-12/, outside the repository; the reviewers' final messages carry no verdicts, and the coordinator does not read the files. Their SHA-256 hashes will be logged here when written. Until the Fable reviews have run, the milestones stay candidates.

## 2026-12-12 12:00 CET — Sealed Opus statement reviews A-E written (not read)

Five Opus hostile statement reviews of commit ad8a89d (protocol: lean/ZetaGap/REVIEW-COMPARISON-PROTOCOL.md) finished; 1,058 lines, 134 items (A 31, B 27, C 25, D 34, E 17). Files in /Users/pruzze/Dev/zeta-sealed-reviews/opus-2026-12-12/, unread; the review worktree is unchanged (git status clean at ad8a89d). SHA-256:

    854b05be96843f2625f918f7e6a302c3a4b614db88c96821c4b29deadb086561  REVIEW-A.md
    a8e7ca795bd92c93d6a8d2b98bebaf27405c9378a62938b658b305038e448c86  REVIEW-B.md
    c761f4a08a06b21a2bf42f422f410bde44e9a71d257371565486dd11870a8fd6  REVIEW-C.md
    a56dcb8cb2b6c10bf96b0edd159454595dd53f6b8c8fc0e68ab3a267e33e7ba2  REVIEW-D.md
    9c3d8a5ab833b5745dca30d9e87084bd0f8917e6800642e238fe41fc6a3fbb0d  REVIEW-E.md

## 2026-12-12 12:05 CET — Lean paper 1, M7 on Opus: Theorem 7.2 assembled; Theorem 1.1 from ZetaRHBounds and LindelofBounds (statement review pending)

Opus prover with two Opus helpers, in the worktree branch lean-m5a; record lean/ZetaGap/PAPER1-M7.md (proof map paper step -> Lean theorem for Theorem 7.2 and Lemma lem:R1). Seven files, 2,248 lines, 74 public theorems: Lemma lem:R1 (lemR1_M7; it was not yet in the tree; error term weaker than the paper's O_P(e^{1/sigma^2}(1+T)^3 L^2) but o(q m(w) L) in the window, which is all Theorem 7.2 uses), the asymptotics in q including the named lemma e^{c/sigma^2} = q^{c/omega^2} (exp_div_sigma_sq_M7, asked for in the M4d record), and the assembly moments_M7, of exactly the type of MomentsInput.moments, with momentsInput_of_bounds and theorem11_of_bounds (hypotheses ZetaRHBounds, LindelofBounds and the lem:scaling conclusion). The GRH nonvanishing in the field feeds prop:nonprincipal; RiemannHypothesisStrip is not used, RH enters through ZetaRHBounds. Coordinator: merged main (M6f) into the branch and added M7Final.lean, theorem11_of_RHbounds : ZetaRHBounds -> LindelofBounds -> Theorem11 and momentsInput_of_RHbounds, by composing with scalingConclusion_holds; main fast-forwarded to f90ba6f. Coordinator re-ran: lake build green (8992 jobs), no sorry/admit/native_decide/axiom in Paper1, #print axioms on all 76 M7 theorems, theorem11_of_RHbounds, momentsInput_of_RHbounds and theorem11_of_moments = [propext, Classical.choice, Quot.sound]. No paper error. Paper1 now 195 files, 63,150 lines, 2,640 theorem/lemma declarations.

State of the formalization of paper 1: Theorem 1.1 (Theorem11 := GRH in the form DirichletLZerosOnLine -> the conclusion) is proved in Lean from two hypothesis structures: ZetaRHBounds (Lemma lem:zetaRH, Titchmarsh 14.2 for zeta under RH) and LindelofBounds (the literature part of Lemma lem:lindelof, Titchmarsh 14.2 for L(s,psi) under GRH). Everything else in the paper is kernel-checked. All of M5a-M5e, M6a-M6f and M7 was proved by Opus and stays a candidate until the Fable hostile statement reviews (protocol: REVIEW-COMPARISON-PROTOCOL.md).

## 2026-12-12 12:16 CET — Sealed Opus statement review F (M7) written (not read)

Group F of the protocol, commit ce388d2 (worktree scratchpad/wt-review-f, unchanged afterwards); 196 lines, 25 items; unread. SHA-256:

    e79086462d5686e17616dc04282749a76b1dc14d7e19f739794837b927bb942b  REVIEW-F.md

## 2026-12-12 12:30 CET — Lean paper 1, M8 on Opus: Theorem 1.1 from GRH alone (statement review pending)

Opus prover, no helpers; record lean/ZetaGap/PAPER1-M8.md. Five files (M8Core, M8Dirichlet, M8Lindelof, M8Zeta, M8Final; about 1,050 lines, 33 public theorems). lindelofBounds_holds : LindelofBounds, unconditionally (the structure's own clauses carry the nonvanishing of L(s,psi) on Re s > 1/2, which is exactly what the proof uses; no reduction to primitive characters needed). zetaRHBounds_of_GRH : DirichletLZerosOnLine -> ZetaRHBounds (via the character modulo 1), also from Mathlib's RiemannHypothesis. Route: a holomorphic logarithm on zero-free discs from primitives of f'/f (Complex.log only at the centre), Mathlib's Borel-Caratheodory theorem, three circles from Mathlib's three-lines theorem, Dirichlet-series bounds on Re s >= 5/4 for L and 1/L, polynomial growth from M5e's partial summation; the zeta clauses near s = 1 through (s-1)/zetaReg(s). theorem11_M8 : Theorem11, i.e. DirichletLZerosOnLine -> Theorem11Conclusion, with no hypothesis structure; also momentsInput_of_GRH_M8. Coordinator re-ran: lake build green (8997 jobs); no sorry/admit/native_decide/axiom/implemented_by/extern/unsafe/opaque in the M8 files or the umbrella; #print axioms on all 33 M8 theorems, theorem11_M8, lindelofBounds_holds and zetaRHBounds_of_GRH = [propext, Classical.choice, Quot.sound]; the definitions Theorem11, Theorem11Conclusion, DirichletLZerosOnLine (GRHStatements.lean, Statement.lean, Defs.lean) are unchanged since the M1 hostile review (fc773a1, 10 Dec). Comment-only pointers to M8 added in the headers of ZetaRH.lean and S4Lindelof.lean. Paper1 now 200 files.

State: the whole of paper 1's Theorem 1.1, GRH => (19/27 - eps) of the zeros in the family are simple in the window, is proved in Lean 4 from the GRH statement alone, kernel-checked, with only the three standard axioms. M5a-M5e, M6a-M6f, M7 and M8 were proved by Opus and are candidates until the Fable hostile statement reviews (protocol REVIEW-COMPARISON-PROTOCOL.md; group G for M8 to be added). Nothing goes outward without Fredrik's decision.

## 2026-12-12 12:39 CET — Sealed Opus statement review G (M8) written (not read)

Group G of the protocol, commit 01a2cb1 (worktree scratchpad/wt-review-g, unchanged afterwards); 180 lines, 23 items; unread. All seven Opus reviews (A-G, 182 items) are now sealed and await the Fable run. SHA-256:

    9d8e43a30c69f33bc1554134fa6b729bef691ef16f623e5d12f6ec79c6062a40  REVIEW-G.md

## 2026-12-12 13:11 CET — README, umbrella header, cleanup, plan for a note

lean/ZetaGap/README.md: status counts recounted (2,838 own theorems: 165 family theorem, 2,673 paper 1; 1,175 vendored; one intentional sorry in FamilyTheorem.lean; 8997 jobs), the scope sentence now says it is the family theorem that is not formalized, and the paper 1 section describes M1-M8, theorem11_M8 and the review status (Opus-proved milestones are candidates until the Fable reviews). Umbrella ZetaGap/Paper1.lean: a first header paragraph naming the final result (comment only; build green). Removed the merged worktree scratchpad/wt-m5a and the local branch lean-m5a (merged into main). New: after-grh/lean-note-plan.md (plan only, preconditions for a note on the formalization) and two PLAN-HUMAN items (the Monday Fable run; the note and grh-lean decisions).

## 2026-12-14 21:36 CET — Södergren replied; follow-up draft

Södergren replied to the endorsement request of 8 December (paraphrase: asks whether the request still stands; would look at it later this week). Standalone Gmail draft (gmail-pse): the request stands, the paper (unchanged, md5 b537855e) attached again with the code. Text and reasoning in letters/sodergren-endorsement-followup.md. Fredrik reads and sends.

## 2026-12-16 23:36 CET — Blind Fable statement reviews A-G started; top-level vacuity review; prior-art search

Fredrik gave the go (Fable usage back). Fredrik sent the follow-up to Södergren on 14 December, 21:48 CET (threaded); no reply yet.
- Seven Fable hostile statement reviews (groups A-G) started per lean/ZetaGap/REVIEW-COMPARISON-PROTOCOL.md (execution notes appended there): fresh worktrees under scratchpad/fable/, prompts identical to the Opus prompts except worktree and output path, outputs to /Users/pruzze/Dev/zeta-sealed-reviews/fable-2026-12-16/. The sealed Opus directory is chmod 000 until all seven have finished.
- One more Fable review aimed only at the top statement (Theorem11, Theorem11Conclusion, DirichletLZerosOnLine and their definitions; junk values such as L(1, chi_0); whether the conclusion can hold trivially; the bridge from a plain GRH statement), worktree scratchpad/fable/wt-top (5ecc394), output REVIEW-TOP.md in the same directory. This is precondition 2 of after-grh/lean-note-plan.md and outside the Opus/Fable comparison.
- An Opus prior-art search for formalizations of results on simple zeros, family zero statistics and mollified moments (precondition 4 of the note plan), output after-grh/prior-art-lean-formalization-2026-12-16.md; a candidate until checked.
- after-grh/literature-after-grh.md section 3.3: the OpenAI release of 12 December (abc, Schanuel, ERH for Dedekind zeta functions, with Lean files; nothing on simple zeros) and the Alpöge abc/Vojta archive (statements 7 December, proofs to Sutherland 12 December, reported obfuscated identifiers).

## 2026-12-16 23:47 CET — Fable review G and the top-level review finished

Fable review G (M8, commit 01a2cb1): 431 lines, 15 items; not compared yet (the Opus file stays sealed until A-F are done). Top-level review (REVIEW-TOP.md, 330 lines, 5 items): all HOLD, five documentation points. Its claims were re-run by the coordinator in the same worktree: the four scratch files elaborate with no errors; `theorem11_M8`, `dirichletLZerosOnLine_of_primitive` (GRH for primitive characters implies DirichletLZerosOnLine, via LFunction_changeLevel) and `o1_form` (the epsilon form of the conclusion gives the paper's o(1) form, uniformly in T) depend only on [propext, Classical.choice, Quot.sound]; each of the four junk closers (positivity, simp, norm_num, decide) fails alone on Theorem11Conclusion, so the sorry in the junk-attempt example is the fallback branch only. The review will be copied into the repository with the others. SHA-256:

    9d51e18e76cb0223071955a4f45ca10cb223d19a03bf8f4344e141fe4896ed23  REVIEW-G.md
    cf95f0989c04556a63da61da5c2bb9d0eb78a2202262690b78b84de15ea2f52e  REVIEW-TOP.md

## 2026-12-16 23:51 CET — Prior-art search for Lean formalizations (Opus); Fable reviews A, D, E, F done

after-grh/prior-art-lean-formalization-2026-12-16.md (Opus agent; candidate until checked). Main finding, verified by the coordinator against the source (github.com/josusanmartin/riemann, submissions/knausgard-rh-bui-heath-brown/submission.json; commit c69fb68 of 23 November 2026): Kristian Muri Knausgård posted on the Riemann.fail board a Lean proof, from Mathlib's RiemannHypothesis, of Bui-Heath-Brown's 19/27 simple zeros of zeta by the Conrey-Ghosh-Gonek mollifier method (184 modules carried compressed in one file; models Fable 5.2 and Opus 5.5; Apache-2.0). So a note on our formalization must cite it and must not claim the first formalization of the CGG method or of mollified moments. Nothing was found that formalizes a simple-zero result in a Dirichlet family, or anything averaged over the characters modulo one prime; the formalized family results found (Johns, D'Souza) average over conductors by pair correlation. Not searched: the live Lean Zulip (login), X, Mathstodon, MathOverflow, zbMATH; Zenodo only first result pages.

Fable reviews finished so far (SHA-256 in scratchpad/fable-hashes.txt, to be entered with the comparison): A (177 lines, 23 items), D (227, 34), E (183, 26), F (443, 17), G (431, 15).

## 2026-12-16 23:53 CET — All seven Fable statement reviews done; Opus reviews unsealed; no FAIL in either set

All seven Fable reviews finished (A 177 lines/23 items, B 216/32, C 165/25, D 227/34, E 183/26, F 443/17, G 431/15). The four review worktrees are unchanged (git status clean at ad8a89d, ce388d2, 01a2cb1, 5ecc394). The sealed Opus directory was made readable again; its SHA-256 hashes are identical to those taken at the lock and to those recorded in this log on 12 December, so the Opus files are the ones written then. Both sets are copied into lean/ZetaGap as PAPER1-{A..G}-HOSTILE-OPUS.md and PAPER1-{A..G}-HOSTILE-FABLE.md, and the top-level review as PAPER1-TOP-HOSTILE-FABLE.md.

First result: neither model reports a FAIL or a rule violation in any group (verdict tables and summary paragraphs checked by grep); every point raised is HOLDS WITH MINOR POINTS (documentation). Per-group counts of MINOR verdicts, Opus/Fable: A 7/6, B 8/9, C 8/7, D 9/6, E 6/3, F 5/7, G 3/4. The item-by-item comparison follows. Fable SHA-256:

    99564787a788393bd49d759dc740ab9debcce8bc84169daeb2d49819e711f288  REVIEW-A.md
    401627019311a7c2ef12cee42ab0b6b71d669d1a22f55d6a35280120c6a2785f  REVIEW-F.md
    952b7b8e49d87e4aff280600e715e88c1a9bbf09c2707861b6f6e0d4cec3568d  REVIEW-D.md
    6f2d2f4a5a3866de9233d60a45394261612e669df3a63f0409ddf85ad9d5335e  REVIEW-E.md
    c77eabb4c4dd14435155e32a5476ac890dbfce3637ef2971d3c24214f5f2972c  REVIEW-B.md
    9d9ecf47a0d340d248e4c778c5ab9a71fa8aeeed6520e748792fe27c8c38acad  REVIEW-C.md

## 2026-12-17 00:03 CET — Opus/Fable review comparison written

lean/ZetaGap/REVIEW-COMPARISON-OPUS-FABLE.md (Opus agent; its own caveat: an Opus judge of an Opus-vs-Fable comparison may lean towards Opus). After aligning the items, 131 of 156 pairs carry the same label; all 25 differences are HOLDS versus HOLDS WITH MINOR POINTS; neither model fails anything the other passes. Points raised by only one model: Opus 24 (15 substantive, mostly record line numbers and outdated record statements; no false alarm), Fable 35 (5 substantive, 27 cosmetic, 3 false alarms). Two of the Fable errors were re-checked by the coordinator and confirmed: `Q2_zero` (S4PropQ.lean:266) formalizes prop:Q for general P, which REVIEW-C-FABLE says is not formalized; `Admissible` (WeightTail.lean:300-303) is stronger than the paper's definition (c2 = 600). Both ran about 30 Lean consumer/vacuity tests; Opus ran #print axioms on about 1,010 theorems, Fable on about 350. 32 action items, all record/docstring fixes or optional lemmas; none changes a Lean statement or the paper.

## 2026-12-17 00:21 CET — Review action items applied; GRH bridge lemma; README and note plan updated

An Opus agent applied the documentation action items of REVIEW-COMPARISON-OPUS-FABLE.md, each checked against its source first: 13 records (each now ends with "After the statement reviews (17 December 2026)") and docstrings/comments in 26 Lean files (line numbers, outdated headers and status lines, the Admissible c2 = 600 caveat, "absolute" for the lem:scaling constant). Rejected with reasons: three Fable false alarms (eq:X at TeX 185; Mk display; the M6e:47 label) and items 30-32 (new lemmas or statement changes outside the brief; noted in the records). New declarations: `dirichletLZerosOnLine_of_primitive` and `dirichletLZerosOnLine_iff_primitive` (GRHBridge.lean; the hypothesis of Theorem11 is exactly GRH for primitive characters; proof from the top-level review) and `momentsInput_holds` (M8Final.lean; MomentsInput needs no hypothesis, by a case split on RiemannHypothesisStrip; theorem11_M8 does not use it). Coordinator checks: lake build green (8997 jobs); no sorry/admit/native_decide/axiom/implemented_by/unsafe/opaque in Paper1; #print axioms of theorem11_M8 and the three new theorems: [propext, Classical.choice, Quot.sound]; mechanical comment-stripped token comparison: 26 Lean files comment-only, GRHBridge.lean and M8Final.lean pure insertions. README review status, after-grh/lean-note-plan.md (preconditions 1, 2, 4 done; 3 and 5 open) and PLAN-HUMAN updated.

## 2026-12-17 11:34 CET — Toolchain bump towards grh-lean (scoping, step a)

Fredrik asked whether the formalization can be called complete and where it could be published. Answer given in chat: only Theorem 1.1 of paper 1 is formalized (conditional on GRH); the family theorem and paper 2 are not. An unconditional Lean statement needs composition with grh-lean (github.com/lsernau/grh-lean, compact edition grh-compact, HEAD 72fead10), whose pins are Lean v4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 (read from GitHub, nothing cloned or built); ours are v4.33.0-rc2 and Mathlib 51e6992e. Fredrik pointed to the remaining weekly budget (38% used, day 4 of 7), taken as the go for step (a): bump lean/ZetaGap to grh-compact's exact pins on the branch lean-bump-v4.35 in a separate worktree and repair what breaks, without changing any statement. Step (b), building grh-lean and composing, is third-party code and waits for Fredrik's explicit yes. Licence for the project's own code is still open (recommended in chat: Apache-2.0 for code, CC BY 4.0 for text).

## 2026-12-17 12:08 CET — Toolchain bump done (lean/ZetaGap on grh-compact's pins)

Fable subagent on branch lean-bump-v4.35 (worktree in the scratchpad), merged into main by fast-forward (89659f6..7f65c78). Pins: lean-toolchain v4.33.0-rc2 -> v4.35.0; Mathlib v4.33.0-rc2 (51e6992e) -> 56a005855ea17e0b0958f73ec801ae140b0a1679 by sha, transitive packages resolved by lake update; Mathlib from lake exe cache get only, nothing third-party cloned or built. Breakage: 29 errors in 17 files, all mechanical (Finset.prod_le_prod -> prod_le_prod₀ and the subset variant; Mathlib.Tactic.LinearCombinationPrime removed, so the vendored additive_combination tactic now carries its 10 helper lemmas and the Expanded type itself; logDeriv_prod's statement and rw behaviour on logDeriv_mul/div; elaboration order of Real.continuousAt_log side goals; one fun_prop measurability gap; one field_simp normalisation). 23 files changed, +151/-59. No statement of any existing declaration changed (agent's signature diff: 4741 -> 4752 declarations, the 11 additions being the tactic helpers); no new maxHeartbeats; 10 vendored files touched, each with a "Modified 2026-12 ... (proof repairs only)" header line; GRHStatements.lean (grh-lean's Props) and FamilyTheorem.lean unchanged (git diff empty). Coordinator re-checked in the worktree: lake build green (9347 jobs); no added sorry/admit/native_decide/axiom/maxHeartbeats lines in the diff; no removed declaration header lines; #print axioms of theorem11_M8, dirichletLZerosOnLine_of_primitive, dirichletLZerosOnLine_iff_primitive and momentsInput_holds = [propext, Classical.choice, Quot.sound]. 431 deprecation warnings remain (future breakage only). Updated: README.md (Lean row), lean/ZetaGap/README.md (status paragraph), formalization-plan.md (dated correction at 0.1). Not changed: latex/family-theorem.tex:2574 names toolchain v4.33.0-rc2 for the repository's Lean code; it must be updated at the next release of the main paper (PLAN). Step (b), building grh-lean and composing, waits for Fredrik's explicit yes.

## 2026-12-17 23:34 CET — Step (b): composing theorem11_M8 with grh-compact

Fredrik's go ("Ja, kör (b)!", 17 Dec). Design: a separate lake project lean/Unconditional that requires ZetaGap by path and grh-compact by git (github.com/lsernau/grh-lean, subDir grh-compact, rev 72fead102f663d5c7a407964a13dc0cf9d977207, the commit read on 26 Nov and 17 Dec), so that ZetaGap itself does not depend on the 76k-line development. grh-compact's src/Main.lean (read on GitHub before cloning) proves LFunction_eq_zero_re : DirichletLZerosOnLine for its own top-level copy of the Prop, whose text is byte-identical to ZetaGap.Paper1.DirichletLZerosOnLine (checked 10 Dec); the capstone is theorem11_M8 applied to it. Building grh-compact runs third-party code (Fredrik's decision, given now).

## 2026-12-18 00:01 CET — Theorem 1.1 of paper 1 unconditional in Lean (candidate until the review)

lean/Unconditional built: lake update cloned grh-lean at 72fead10 and resolved every other package to exactly ZetaGap's pins (manifests compared); Mathlib from the cache. Pre-build search of grh-compact/src (794 files, 112,827 lines; the README's "about 76,000" is presumably a different count): no #eval/run_cmd/initialize/IO/extern/implemented_by/unsafe/axiom/sorry/native_decide/skipKernelTC, no elab/macro/syntax declarations, no import Lean; Challenge.lean (sorry stubs for the comparator) not imported; lakefile.toml sets maxHeartbeats 4000000 and --tstack only. DirichletLZerosOnLine's defining text compared byte-for-byte (cmp) with ZetaGap's copy. lake build: Build completed successfully (10145 jobs), 1452 s wall, peak RSS 7.2 GB, no errors. Capstone (lean/Unconditional/Unconditional/Theorem11.lean, written by the coordinator): Unconditional.dirichletLZerosOnLine := LFunction_eq_zero_re; Unconditional.theorem11 : ZetaGap.Paper1.Theorem11Conclusion := theorem11_M8 dirichletLZerosOnLine. #print axioms of both and of LFunction_eq_zero_re: [propext, Classical.choice, Quot.sound]. A narrow hostile Fable review of the composition and the trust base follows; until then this is a candidate.

## 2026-12-18 09:51 CET — Licence settled; composition review written (kernel replay re-running)

The machine crashed in the night. The Fable review lean/Unconditional/COMPOSITION-HOSTILE-FABLE.md had been written (items 1-4 HOLDS: name resolution, the hypothesis is GRH and the types match by delta plus proof irrelevance of one Nat.AtLeastTwo proof, axioms environment-wide, pins and clean checkouts; item 5 MINOR, README taste); item 6 (leanchecker) was interrupted with placeholders left in the file. Applied from item 5: lean/Unconditional/README.md (the family aggregate, not per character; grh-compact's attribution as in its own README; the lakefile sentence; Sutherland's shortgrh page as read on 26 November and the "read through" sentence attributed to grh-lean's top-level README); the stale pin sentence in GRHStatements.lean's header (comment only). The review notes that the coordinator's brief named the wrong TeX file (grh-family-simple-zeros.tex instead of after-grh/paper1-arxiv/cgg-family-arxiv.tex); the reviewer used the right one. Rebuild and leanchecker replays (Unconditional, ZetaGap, grh-compact's Statements, Main, New, Lib) are running.

Licence (Fredrik, 18 Dec: "Licens tror jag att du har bäst koll på. Vi kör enligt best practice"): copyright Fredrik Prüzelius; code Apache-2.0 (root LICENSE, a copy of LICENSES/Apache-2.0.txt), the licence of Mathlib and of all vendored code; text and data CC BY 4.0, the licence already used for every Zenodo record (Creative Commons advises against CC licences for software, hence the split); third-party material unchanged; letters/ not covered (export-ignored). README "Licence" section replaces the "not settled" sentence; NOTICE opens with the project's own licence. Precondition 3 of the note plan is done. The repository stays private; publishing it is a separate decision.

## 2026-12-18 09:59 CET — Composition review complete: HOLDS (no longer a candidate); leanchecker memory incident

Rebuild after the header edit: ZetaGap 9347 jobs, Unconditional 10145 jobs, green. leanchecker replays (from lean/Unconditional): Unconditional exit 0 (9 s), grh-compact Statements exit 0 (33 s), Main exit 0 (11 s); ZetaGap and New killed by the system (exit 137, out of memory), Lib stopped by the coordinator when Fredrik got macOS's "out of application memory" dialog (57 GB attributed to IntelliJ, the host of the Claude Code terminal). The night's crash was most likely the reviewer's own leanchecker run. Whole-group replays are not repeated; item 6 and the overall verdict in COMPOSITION-HOSTILE-FABLE.md completed by the coordinator: HOLDS for the composition. Unconditional.theorem11 is therefore no longer a candidate.

Fredrik's decisions (18 Dec, after being told that the private repository's history holds third-party PDFs, letters and the planning files): a NEW public repository with one commit holding exactly the git-archive content (the content of the Zenodo snapshots), the private repository unchanged; and a separate Zenodo record of type Software for the Lean formalization (Apache-2.0), with its own DOI.

## 2026-12-18 10:00 CET — Pre-publication sweep for the public repository

Public content = git archive HEAD; last public snapshot 230d3b5 (2.6, 7 Dec), 307 public files changed since. Sweep (repository rule of 23 Aug: no private-mail quotes, no correspondence deliberation): WORKLOG (a quoted phrase from a private reply and a remark on its origin; a third party's health; the endorsement code; two Gmail draft ids) and PLAN.md (the code, a draft id, and a sentence on whom else to ask) edited in place to factual paraphrase. The four endorsement-related review files (prompts and reports of the style and endorser-perspective rounds of 7-8 Dec) are export-ignored, as they already were for paper1-provenance.zip. Older mentions of the code (WORKLOG of August-November) were in earlier public snapshots and stay (fix-forward). Quoted text in the new WORKLOG lines is Fredrik's own or the project's.

## 2026-12-18 10:06 CET — Public repository created; Zenodo Software draft filled (STAGING FREEZE)

Public repository https://github.com/pruzze/zeta-explorations-public (created by Claude with gh on Fredrik's instruction): one commit 4825e3c, "Public snapshot of zeta-explorations at d2493a2", whose tree is exactly git archive of d2493a2 (133 top-level entries; no letters/, after-grh/, PLAN-HUMAN.md, PLAN-ARCHIVE.md or third-party PDFs). The private repository is unchanged. Zenodo draft https://zenodo.org/uploads/25375796, reserved DOI 10.5281/zenodo.25375796, from after-grh/lean-software/zenodo-description.md: Software; title, creator (ORCID, Independent researcher), 2026-12-18, version 1.0.0, Apache-2.0, copyright line, five keywords, description of five paragraphs, six related works (isSupplementTo paper 1 v3 DOI; isIdenticalTo the public repository; references grh-lean at 72fead10, Mathlib at 56a00585, Riemann.fail's Knausgard submission at c69fb689, Sutherland's shortgrh page), repository URL and programming language Lean; public. Read back through the API: all fields as intended. File not yet attached: ~/Downloads/zeta-lean-staging/zeta-explorations-public-4825e3c.tar.gz (git archive of 4825e3c, 19,750,582 bytes, md5 b03b2ab5caf69f9b667bbaf15d4d2b6e). STAGING FREEZE: Fredrik drags the tarball, reads the draft and clicks Publish. After publication: the DOI goes into the READMEs of both repositories (fix-forward commit).

## 2026-12-18 22:51 CET — Lean formalization published on Zenodo (doi:10.5281/zenodo.25375796)

The first upload of the tarball stalled (the draft's file entry stayed "pending" with size 0, so Publish was disabled); Fredrik removed it and uploaded it again, and published the record on 18 December. Read back through the API: status published, DOI 10.5281/zenodo.25375796 (concept DOI 10.5281/zenodo.25375795), one file zeta-explorations-public-4825e3c.tar.gz, 19,750,582 bytes, md5 b03b2ab5caf69f9b667bbaf15d4d2b6e (the staged file), metadata as filled. Fix-forward: the DOI added to README.md (Lean section), lean/ZetaGap/README.md and lean/Unconditional/README.md; after-grh/lean-software/zenodo-description.md marked PUBLISHED. The public repository gets a second commit with the new public content.

## 2026-12-18 23:29 CET — Draft announcement for the Lean Zulip; Riemann.fail not a fit

Fredrik wants to announce the formalization (18 Dec). Riemann.fail checked at the source (CONTRIBUTING.md, .github/ISSUE_TEMPLATE of github.com/josusanmartin/riemann): both boards score theorems about the zeros of the Riemann zeta-function, and the Research evidence form asks for a bound on those statements, so the family theorem has no place there. Draft post for the Lean Zulip in after-grh/lean-software/zulip-post-draft.md; Fredrik posts it himself.

## 2026-12-18 23:32 CET — Lean Zulip read: where the announcement fits

Read the web-public channels of leanprover.zulipchat.com (not logged in; search and topic reads only). Recommendation: a new topic in #AI authored projects, where AI-written formalizations are announced one topic per project. Findings, the community expectations for releases (#general, 14 Dec) and our gaps against them (Lean v4.35.0 against the community GRH repository's v4.37.0, no comparator setup, deprecation warnings) recorded in after-grh/lean-software/zulip-post-draft.md; the draft now shows the formal statement.

## 2026-12-19 09:45 CET — Lean upgrade started: v4.37.0 and the community GRH repository

Fredrik's go ("Ja, kör uppgraderingen!"). Fable subagent on branch lean-bump-v4.37 in a worktree: ZetaGap to Lean v4.37.0 / Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a; lean/Unconditional to require leanprover-community/riemann-hypothesis at 7debf309b516d638efd26ab3da8f8975bae00ac5 (readable edition of grh-lean 72fead1, Lean v4.37.0, adds Tau Ceti v4.37.0 and literature-links) instead of lsernau/grh-lean compact; a comparator setup for the capstone (not run locally); mechanical removal of deprecation warnings. Trust base: Mathlib from its official cache only; GRH and Tau Ceti built from source (the community repository's CACHE.md states its cache verifies nothing). No kernel replays of large module groups. Result is a candidate until reviewed; afterwards a Zenodo version 1.1 and a new public snapshot.

## 2026-12-19 11:37 CET — Lean v4.37.0 and the community GRH repository merged (coordinator-reviewed)

Fable subagent, branch lean-bump-v4.37 (25a6325, aa071bf, 19612b2), merged as c7bf4b8. ZetaGap on Lean v4.37.0 / Mathlib b19a33db (19049 jobs, 239 s clean, largest process 6.1 GB). lean/Unconditional requires leanprover-community/riemann-hypothesis 7debf309 (with Tau Ceti v4.37.0 = 8da081f3 and literature-links 330833d6, all transitive pins equal to that repository's manifest); GRH (811 modules) and Tau Ceti (5,962) compiled from source, no artifact cache (32611 jobs, 1413 s, memory growth at most 3.3 GB); scans of both sources clean. Findings: at this Mathlib the former irreducible_defs (arithmetic of R, Bochner integral, fderiv, nhds, IsBigO, ...) are hidden only by the module system, which our non-module files see through, causing deterministic timeouts; fixed by ZetaGap/Prelude/RealIrreducible.lean (attribute [irreducible] on 39 such definitions, elaboration only); a Lake trace blow-up from non-module imports (one trace 1.2 GB, lake stack overflow), fixed by allowNonModules = true. Repairs proof-level only (13 API repairs, 5 explicit-argument rewrites, 31 vendored files with updated headers); two name clashes with Tau Ceti resolved (vendored DifferentiableAt.ofReal_comp made private, statement and proof unchanged, used once; one simp only replaced by rw in S4GaussInduced). Deprecation warnings 431 -> 19 (12 in FamilyTheorem.lean, untouched by rule). Comparator files for the capstone (Challenge.lean with the one sorry, comparator.json, an inactive workflow draft); Comparator not run (memory).

Coordinator checks: no added sorry/admit/axiom/native_decide/maxHeartbeats outside Challenge.lean; the only removed declaration headers are the private change and a proof-only repair of the vendored lemma hf; Statement.lean, Defs.lean (one import added), FamilyTheorem.lean and the def text of GRHStatements.lean unchanged; #print axioms of Unconditional.theorem11, Unconditional.dirichletLZerosOnLine and theorem11_M8 = [propext, Classical.choice, Quot.sound] and ZetaGap.Paper1.DirichletLZerosOnLine = DirichletLZerosOnLine by rfl, run by the coordinator in the new build (4.8 GB); GRH checkout clean at 7debf309. The Mathlib definitions the statement uses (DirichletCharacter.LFunction, analyticOrderNatAt, analyticOrderAt, Set.ncard, finsum, DirichletCharacter, Real.log, Finset.filter, Nat.card) compared in source between 56a0058 and b19a33d: identical, or differing only in the name of a lemma inside a proof term (analyticOrderAt, Finset.filter) or in being generated by to_additive from finprod (finsum, same body). README wording on Tau Ceti corrected to its own README. The poisoned build directory (3.8 GB) in the agent worktree is left for Fredrik to delete (deletion was refused to the agent and to the coordinator by the permission settings). Next: Zenodo version 1.1 and a new public snapshot.

## 2026-12-19 12:41 CET — Zenodo version 1.1.0 drafted; DOI in the READMEs

Fredrik's go ("Ja, kör Zenodo-utkastet!"). "New version" of record 25375796: draft https://zenodo.org/uploads/25416450, reserved DOI 10.5281/zenodo.25416450, filled from after-grh/lean-software/zenodo-description.md (new section "Version 1.1.0"): version 1.1.0, date 2026-12-19, description of six paragraphs (adds "Changes from version 1.0.0": Lean v4.37.0, Mathlib b19a33db, the community GRH repository 7debf309 in place of grh-lean compact, statement files unchanged, Mathlib definitions compared, Comparator setup not run), related works eight (Mathlib now b19a33db; added leanprover-community/riemann-hypothesis at 7debf309 and TauCeti at 8da081f3; the rest as in 1.0.0). Read back through the API: all fields as intended, no file yet. The "Archived" paragraphs of README.md, lean/ZetaGap/README.md and lean/Unconditional/README.md name version 1.1.0 (doi:10.5281/zenodo.25416450) and keep version 1.0.0 (doi:10.5281/zenodo.25375796, commit 4825e3c). Zulip draft updated for 1.1.0. Sweep of the public content changed since the last public snapshot (43b401a; WORKLOG, formalization-plan.md, NOTICE, READMEs, Lean files): no private correspondence. Next: public snapshot of this commit, tarball, STAGING FREEZE.
