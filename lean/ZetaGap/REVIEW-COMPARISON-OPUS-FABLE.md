# Comparison of the Opus and Fable hostile statement reviews, groups A-G (paper 1 in Lean 4)

Status: 2026-12-16 23:59 CET, written by an Opus agent (Claude Opus 5.5 subagent) for the coordinator. Read in full: the fourteen reviews `PAPER1-{A..G}-HOSTILE-OPUS.md` (Opus, 12 December 2026) and `PAPER1-{A..G}-HOSTILE-FABLE.md` (Fable, 16 December 2026) and the protocol `REVIEW-COMPARISON-PROTOCOL.md`. Checked against the sources, read-only, at HEAD f59f216 (the TeX `after-grh/paper1-arxiv/cgg-family-arxiv.tex` is unchanged since ad8a89d and 01a2cb1, `git diff --stat` empty; none of the records or Lean files named in the action items changed after the commit its group reviewed, `git log` checked file by file): the paper at the disputed lines (183-188, 238-242, 349-361, 803-808, 1038-1044, 1112-1117, 1186-1210, 1245-1254, 1286-1296, 1326-1337, 1519-1545, 1555-1562, 1586-1592, 1632-1648, 1698-1726, 1800-1810, 1092-1099, 2036-2043, 2101-2106); the records PAPER1-M5b/M5c/M5d/M5e/M6a/M6a-completion/M6c/M6d/M6e/M6f/M7/M8.md at the cited lines; the Lean files WeightTail.lean, Residues.lean, S4PropQ.lean, S4DnuBound.lean, S4Principal.lean, S4Eprime.lean, S4Split.lean, S4ColumnMellin.lean, S4Delta.lean, S5Cont.lean, S5SsumADefs.lean, S5BMellin.lean, S5Remaining.lean, S5SsumTrivial.lean, S5TrivialPrep.lean, S5TwistDefs.lean, M7R1Defs.lean, M7Asymp.lean, M7Moments.lean, MomentsInput.lean, M8Final.lean, ZetaRH.lean, S4Lindelof.lean at the cited lines (grep/sed). Run: one scratch file `compare-scratch/T5.lean` (in this session's scratchpad, `lake env lean` from lean/ZetaGap against the existing build), which compiles without error: it confirms Opus G's claim that `MomentsInput` is provable with no hypothesis (by cases on `RiemannHypothesisStrip`), the one-liner `RiemannHypothesisStrip → MomentsInput`, and `#check @Q2_zero` (S4PropQ.lean:266, Q₂^{(0)} for every admissible P). Nothing in the repository was modified except this file; nothing was committed. Every classification below (aligned item, substantive/cosmetic/false alarm, correct/wrong) is the comparer's judgement unless it says "verified", which means checked against the TeX, the file or Lean as stated.

## Summary

* **No FAIL in either set, and no item where one model fails what the other passes.** Both sets agree that every item holds; all differences are between HOLDS and HOLDS WITH MINOR POINTS (HWMP).
* **Verdict agreement.** Aligning the items (the two models cut them differently in every group; see "Per group") gives 156 aligned pairs, of which 131 (84%) carry the same label. The 25 differences split almost evenly: 13 where Fable marks a minor point and Opus says HOLDS, 12 the other way. In most of them the two reviewers name the same fact and only label it differently (for example `MkExt_eq_Mk` carrying `ZetaRHBounds`: Opus calls it taste under HOLDS, Fable a minor point under HWMP). The alignment is the comparer's; the rate moves by a few points with a different cut.
* **Unique points.** Opus raised 24 points that Fable did not: 15 substantive, 9 cosmetic, no outright false alarm (one proposed paper fix is unnecessary, and one proposed line correction is itself off; see C and E). Fable raised 35 points that Opus did not: 5 substantive, 27 cosmetic, 3 false alarms (two wrong line-number complaints, one arguable record criticism). About 25 points were raised by both.
* **Who found what.** Opus's unique points are mostly record misstatements and line-number drift that Fable checked and declared correct (records M5b, M5c, M5d; the M6a-completion line 806; the stale status lines of M6e, M6f, M7; the hypothesis list of M5e) and two structural findings: `MomentsInput` is provable outright after M8 (verified in Lean here), and the record's "absolute constant" reading of lem:scaling. Fable's unique substantive points are three line numbers and a stale header in M7 that Opus missed, the stale Residues.lean header, and the `ZetaRH.lean` structure docstring. Fable's cosmetic points are more numerous (docstring suggestions, redundant hypotheses).
* **Factual errors inside the reviews.** Fable: states once that Lean's `Admissible` is the paper's definition (B, item 16; its own A and F reviews say the opposite, and WeightTail.lean:300-303 says it is stronger); lists "prop:Q for general P is not formalised" under not-checked (C; false, `Q2_zero` exists, misled by the stale Residues.lean header that Fable's own B review flagged); calls H₂ homogeneous of degree −3 (C, items 10 and 18; it is −4, the result L^{3−i} is still right); declares the M5b/M5c/M5d line numbers correct when several are off. Opus: cites lem:orth as 1534-1541 in E (it is 1522-1529, as Opus's own D says); cites the M6d record's sentences at lines 173 and 226 (they are 57 and 110); proposes the line range 1638-1640 for the Φ_κ "so that" clause (it is 1640-1642). None of these affects a verdict.
* **Depth.** Consumer, vacuity and probe tests compiled in Lean: Opus about 32 (7, 3, 2, 5, 3, 4, 8 in A-G) plus a MetaM syntactic-equality check (F), a Python rational check of `Q2` (B) and git checks of the commits (C); Fable about 30 (4, 5, about 6, 0, 8, 2, 5), including two identities Opus did by hand (`Aloc` against the paper's local factor in E, F₁ at p ∣ k' in B). `#print axioms` coverage: Opus about 1,010 theorem names (every public theorem in A, C, E, F), Fable about 350 (every public theorem in F; main theorems elsewhere). Both read the same paper ranges; Fable read records' line numbers more often by spot check, Opus more often line by line, and Opus's line-number findings hold up where Fable's "all correct" does not.

## Per group

Notation: O-n is Opus's item n, F-n is Fable's item n. "S" substantive, "C" cosmetic, "FA" false alarm. "Verified" as in the status line.

### A (M6a, M6a-completion, M6b; commit ad8a89d)

**Alignment.** Opus has 31 items, Fable 23. Fable folds O-2/3/4 into F-2, O-5/6 into F-3, O-9 and O-11 (`summable_norm_Eprime_term`) into F-6, O-12/14 into F-9, O-16/17 into F-12, O-21/22 into F-15 (with `gaussSum_inv_eq_sum_e` in F-16), O-30/31 into F-22. O-28 (`Admissible` as an item of its own) has no Fable row; Fable treats it as D1 under F-7 and F-20.

**Verdicts.** 20 of 23 aligned pairs agree. Differences: F-13 (`Enu`, HWMP for the unstated independence of `Enu` from the choice of `qb`; O-18 HOLDS); F-15 (`deltaKD`, HWMP for the docstring; O-21/22 HOLDS); F-20 (`column_eq_lineInt`, HOLDS though Fable says its D1 applies; O-27 HWMP). Same facts, different labels.

**Raised by both.** `Admissible` uses c₂ = 600 (paper ≈ 29.3), so the theorems assuming it are weaker than the paper on σ ∈ (1/2400, ≈1/117], harmless for the consumer, and the records' "no statement is weaker than the paper's" understates this (verified: WeightTail.lean:300-303; PAPER1-M6a-completion.md:27,38; PAPER1-M6b.md:43,116). `Apsi` is a `tsum`, not the continuation of prop:Anu (S4ColumnMellin.lean:32-33). PAPER1-M6a.md:28 should record that the two `Gamma…` names print the standard axioms. A named lemma producing `qb` would spare each consumer the Bezout construction (both built it in scratch).

**Opus only.**
1. `Eprime_le`'s coefficient hypothesis ‖a(n)‖ ≤ Bτ₃(n)log³n forces a(0) = a(1) = 0 (log 1 = 0, τ₃(0) = 0). S (matters to a consumer of the general form). Correct by inspection of the statement.
2. Line references: "With a = a_ν …, I = I_ν" is TeX 805, cited as 806 in PAPER1-M6a-completion.md:15,33,105, S4Eprime.lean:53, S4Split.lean:155,157,167; "χ ↦ χ̄ permutes" is 805-806, cited as 806-807 in S4Split.lean:179,194 (and "line 807" in PAPER1-M6a-completion.md:105). S (line numbers). Verified.
3. `tsum_tail_le` docstring could point to the summability theorem. C. Correct.

**Fable only.**
1. `deltaKD` docstring (S4Delta.lean:42) should say it is the paper's δ for K ∣ k. C. Correct.
2. `Enu`'s value does not depend on `qb`, but this is not stated. C. Correct.
3. The integrability of `Iexact`'s integrand is proved inside `Iexact_eq` but not exported. C. Not verified (plausible).
4. "(eq:X) is lines 184-188, not 185-188 (the display begins at 184)". FA. Verified: `\begin{equation}\label{eq:X}` is line 185, the display 186-187; the record's 185-188 is right.
5. S4Exact.lean header cites "Lemma 3.2" for lem:V. C. Not verified (immaterial).
6. `0 < T` is redundant next to `Admissible σ T` with `0 < σ` in `Eprime_le`. C. Correct.

**What was run.** Opus: `#print axioms` on all 173 theorems of the 13 files, pp.parens on 16 definitions and 18 statements, 7 consumer/vacuity tests (`exists_qb`, `Admissible (1/10000) 1`, the (eq:split) consumers of Theorem 7.2 lines 2090-2091, the `decompTerm` column shape), a misc file (periodicity of `e`, `muPhi k 0 = 1`). Fable: 54 `#print axioms`, 11 `#print` and 10 `#check` with pp.parens, 4 consumer tests (`qb_exists`, an `Admissible` witness, `split_one` with `Eprime_a1_le`, `split_two` with `Enu_eq_decomp`), greps. Not checked: both list the upstream definitions (M1-M5) and the proofs; Opus also the numerical constants and the root-namespace `e`; Fable also the S4GaussInduced helpers against any text and the discharge of `Admissible (sigma q) T` in Section 7.

**Contradictions.** (eq:X) line: resolved in Opus's favour (above). No other.

### B (M6c, M6d; commit ad8a89d)

**Alignment.** Opus 27 items, Fable 32. Fable splits O-B1 into F-1/F-5/F-8, O-B4 is F-2, O-B10 is F-12/F-13, O-B11 is F-14/F-15, O-B13 is F-17/F-18, O-B15 is F-19/F-20, O-B17 and O-B18 are F-21, O-B20 is F-23/F-24, O-B22 and O-B23 are F-26, O-B24 is F-27/F-28.

**Verdicts.** 22 of 27 agree. Differences: O-B2 vs F-3 (`LindelofBounds`, Fable HWMP for the redundant `2 ≤ K`); O-B5 vs F-6 (`mollsum`, Fable HWMP although its text says "Minor point: none of substance", an internal inconsistency); O-B17 and O-B22 vs F-21 and F-26 (Fable's HWMP row covers them because of y ≥ 2); O-B20 vs F-23/F-24 (Opus HWMP for `Admissible`, Fable HOLDS).

**Raised by both.** Paper line 1115 "F₁ = 0 otherwise" is not the series value for a prime p ∣ k' (it is log p), harmless because (l,k') = 1; neither record lists it (Fable checked both sides in Lean; Opus by hand). The added hypothesis y = q^θ ≥ 2. The unused radius hypotheses of `lineInt_sub_eq_resCirc` (taste).

**Opus only.**
1. PAPER1-M6c.md:56 "Nothing is weaker than the paper." contradicts the record's own Deviation 4 (y ≥ 2) and omits `Admissible`. S (record). Verified.
2. Neither M6c nor M6d mentions that `Admissible` has c₂ = 600 (PAPER1-M6d.md:57 "Nothing is weaker than the paper except the hypothesis y ≥ 2"). S (record). Verified.
3. `lemDnu_bound` requires 2 ≤ q^θ also for its ν = 1 clause (S4DnuBound.lean:315). C. Verified.

**Fable only.**
1. `2 ≤ K` is redundant with `ψ ≠ 1` (S4Lindelof, S4Anu). C. Correct.
2. State y ≥ 2 once as a standing requirement of the Section 4 statements. C.
3. The M6d record's review point 9 (`Q1`, `Q2` against 1276-1287) is done. C (informational).
4. Residues.lean:22-29: the header still says "Q₂^{(0)} for general P … is not formalized; nothing in the chain to Theorem 1.1 consumes it". Stale since S4PropQ.lean:266 `Q2_zero` (and `lam_eq_of_Q2` is consumed by M7). S (misstatement in a file). Verified (header read; `#check @Q2_zero` compiles).

**What was run.** Opus: 48 `#print axioms`, pp on 13 objects, 3 kernel tests (`resCirc` and `lineInt` normalisation, a Theorem 7.2-shaped consumer of `propNonprincipal'`), a Python exact-rational re-implementation of `Q2` (confirms that Q₂'s formula needs P(1) = 1). Fable: 46 `#print axioms` plus `theorem11_of_moments`, pp on 50 objects, 5 tests (`resCirc` normalisation, `propReduction` composed with `res_Whatsum_calD`, `propNonprincipal'` in Theorem 7.2's form, `F1z k' p s = 0` and `F1ser (1 mod k') p s = log p` for p ∣ k'). Not checked: both the proofs and M6b's definitions; Opus the M6e consumers' own fidelity; Fable the radius convention of lem:scaling and (explicitly) the Q₂ numerical remark that Opus did run.

**Contradiction.** Fable F-16: "`Admissible σ T`, which is the paper's Definition (line 240-241)". Opus O-B12(b): it is stronger (c₂ = 600). Resolved for Opus: WeightTail.lean:300-303 says "the paper's c₂ (about 29.3) is smaller, this hypothesis is stronger than the paper's admissibility"; Fable's own reviews A (D1) and F (item 13) say the same.

### C (M6e, M6f; commit ad8a89d)

**Alignment.** 25 items each, cut almost identically. O-12 corresponds to F-15 and F-16; O-16 to F-15 and F-18; O-25 (rule compliance and bookkeeping) has no Fable row.

**Verdicts.** 20 of 24 aligned pairs agree. Differences: O-4 vs F-5 (Fable HWMP for record wording, see below); O-6 vs F-7 (Fable HWMP for the range wording of `GfEu_f1_eq`); O-19 vs F-20 (Opus HWMP: a line-integral bound is met by the junk 0 of a non-integrable integrand); O-21 vs F-22 (Opus HWMP: `MomentsInput` did not supply `ZetaRHBounds`).

**Raised by both.** `GfEu_hasProd` is called "exact" in PAPER1-M6e.md:41 but its τ-weighted summability is only a sufficient condition (verified). `exists_zetaReg_local` carries `ZetaRHBounds` for an unconditional fact (taste). The union over ρ of `VSc ρ` covers the paper's punctured disc (Opus: except the single point s = 19/20, which is exact; Fable: "up to the boundary").

**Opus only.**
1. PAPER1-M6e.md:108 (Deviation 3) and S4Principal.lean:34-35 say the paper's second error constant in lem:scaling is absolute; Opus says it depends on P (line 1330 has ≪_P) and proposes the paper write O_P at 1293 and 1335. S. The record half is correct; the paper half is unnecessary: the paper's standing convention (lines 360-361) lets every implied constant depend on θ, P, A, T₀, so the unsubscripted O at 1293 already allows dependence on P. Verified. Comparer's judgement: fix the record and docstring, leave the paper.
2. The line-bound lemmas bound `lineInt`, which is 0 for a non-integrable integrand; integrability is carried by the shift identities. C. Correct.
3. `MomentsInput.moments` supplies `RiemannHypothesisStrip`, not `ZetaRHBounds`, so M7 must carry `ZetaRHBounds`. S at ad8a89d, correct (verified MomentsInput.lean:33-46); superseded by M7Final and M8 (`zetaRHBounds_of_GRH`), no action left.
4. PAPER1-M6e.md:1 and PAPER1-M6f.md:1 still say "Not committed …; not yet reviewed by anyone." S (record). Verified.

**Fable only.**
1. PAPER1-M6e.md:47 calls `exists_norm_Aq1Eu_sub_one_le` "stronger: uniformly on ℛ (the paper uses it at the point)"; Fable says the paper's argument (1251-1253) is on ℛ, so the Lean statement equals the paper's. FA (arguable). Verified: prop:euler states A^{(ν)} = 1 + O(q^{−4/5}) "there", i.e. at the point (1207-1208); only the proof's justification mentions ℛ. The record is defensible.
2. PAPER1-M6e.md:53, the range of `GfEu_f1_eq`: say "on a range containing that of (eq:D1int), (eq:D2int)". C.
3. PAPER1-M6e.md:45, "the paper's constant is not stated" reads like a remark on the paper. C. Verified wording.
4. `scalingRes1/2`: give the reason no relation between r₁ and r₂ is needed. C.
5. Lint (`hq`, `h6` unused); already in the record. C.
6. `Ap1Eu_point` docstring: say `Ap1Eu` is the p ≠ q formula. C.
7. ZetaRH.lean header's claim about grh-lean is outside scope. C.

**What was run.** Opus: `#print axioms` on all 305 public theorems, pp on 17 objects, 2 consumer tests (the Theorem 7.2 quantifier order from `thmPrincipal_RH`; joint satisfiability of `ScalingConclusion`'s hypotheses at θ = 1/4, q ≥ 2^60), git checks that the two commits add only new files. Fable: 68 `#print axioms`, pp on 29 definitions and 13 theorems, one consumer file with about six checks (Theorem 7.2-style consumer of `thmPrincipal_RH`, `ScalingConclusion` at i = 4, junk probes, log y = θL, `perronKerS4` against the paper's kernel, `zetaInvReg` values). Not checked: both the proofs, the internal helper families, the numerical value ≈ 570, Titchmarsh from the book; Fable additionally "prop:Q for general P is not formalised" (see contradiction).

**Contradictions.** (i) Fable's not-checked list says prop:Q for general P is not formalised; Opus B-24 and Fable B-27 review `Q2_zero`. Resolved: `Q2_zero` exists (S4PropQ.lean:266, `#check` run here); Fable C was misled by the stale Residues.lean header. (ii) The constant of lem:scaling's second error: the record and Fable say the paper's is absolute, Opus says it depends on P. Resolved: under the convention at 360-361 the paper's constant may depend on θ, P; the record's "absolute" is wrong, no paper change is needed. (iii) Fable item 10 calls H₂ homogeneous of degree −3 and item 18 writes |H₂| ≍ L³; Opus writes |H₂| ≍ L⁴. Resolved for Opus by hand: H₂ = −(x+w')(w−x)²/(x⁵w(w+w')) has numerator degree 3 and denominator degree 7, so degree −4; the rescaling L^{−i}·L^{−3}·L⁴·L² = L^{3−i} is then right. Fable's slip is in its reasoning only.

### D (M5a, M5b, M5c; commit ad8a89d)

**Alignment.** 34 items each. O-15 corresponds to F-16 and F-17; O-20/21 to F-22; O-29 to F-31 and F-32; O-14 to F-14/F-15; O-34 (axioms) has no Fable row (Fable reports axioms in its status paragraph).

**Verdicts.** 29 of 33 aligned pairs agree. Differences: O-8 vs F-8 (Opus HWMP: `Ifun` is proved only at (s₁,s₂)); O-18 vs F-20 (Opus HWMP: `GCond` counts pairs in both classes once); O-25 vs F-26 and O-29 vs F-31 (both name the same point, that the integrability of `Dker` on Re u = 1 is not exported, but attach it to different items).

**Raised by both.** `Mk` at α+β = 0 evaluates `riemannZeta 1`; `MkExt` is the extension. `Dker` integrability on Re u = 1 is not a named theorem. The step RH ⇒ `ZetaRHBounds` is not formalised (superseded by M8). `exists_norm_XK_le` carries ‖α‖,‖β‖ ≤ 1/8 beside the C₀/L bound.

**Opus only.**
1. `ZetaRHBounds.compact_bounds` docstring: "the same functions" includes ζ and 1/ζ (j = 0). C.
2. `GCond` counts a pair in both classes once; the consumer pays at most a factor 2. C. Correct.
3. `Ifun` is defined for general (z₁,z₂), the identity proved only at (s₁,s₂). C. Correct, but Fable's sharper observation (every (z₁,z₂) in the polydisc of radius 1/8 is an (s₁,s₂)) makes it moot.
4. PAPER1-M5c.md:153: "(1+|v|)^{1/2} is the convexity bound" should read "follows from the convexity bound" (convexity gives 1/4+ε on the critical line). S (claim about the paper, minor). Verified wording.
5. Line numbers: PAPER1-M5b.md:13,30 cite P̂ as 1561 (it is 1560); PAPER1-M5c.md:13,29,151,156 cite "|S| ≪ L³ trivially" as 1803 (it is 1805; the bound for 𝓜_κ is 1803-1805); PAPER1-M5c.md:32 cites `XK_mul_gK_neg` as 1712-1713 (1716-1717); :33 the residues as 1713-1716 (1709-1710 and 1717-1719); :14,30 the remaining integrals as 1716-1724 (1719-1725); :155 "move both lines" as 1590 (1591). S (line numbers). Verified. The same drift is in S5BMellin.lean:3,6,25, S5Remaining.lean:3,123, S5SsumTrivial.lean:3,123 (found here; Opus did not list the docstrings for M5c).

**Fable only.**
1. PAPER1-M5a's "weaker" label for `afe_identity` could read "exact on the paper's domain of use" (polydisc). C. Correct.
2. `lemSsum_b` and `norm_Ssum_le_L3` give ∃ K without 0 ≤ K. C. Not verified (plausible; `lemSsum_b_nonneg` exists at S5SsumBound.lean:531).
3. `lemG_second`'s constant is uniform in c ∈ [0, c₀]. C.
4. `deriv_bounds` is the only field without a ζ ≠ 0 conjunct. C. Correct.
5. lem:stirling(c)'s "real and even" deferred by M5a and not taken up by M5b/M5c. C.

**What was run.** Opus: 37 `#print axioms`, pp on 10 statements and 9 definitions, 5 consumer tests (T1 the thm:twisted form of `exists_norm_XK_le`, T2 `orth_nat` at b = 1, T3 `Mk` at α+β = 0, T4 the line-1689 form of `exists_norm_VK_le`, T5 the D*_κ instance of `lemSsum_b`). Fable: 54 `#print axioms` (including the consumers `MkExt_eq_Mk`, `thm_twisted`), pp on every main statement, greps; no consumer test. Not checked: both the proofs, Titchmarsh from the book, the later Section 5 milestones; Fable also the lines around 1780.

**Contradiction.** Fable item 34: "Line numbers quoted by the records were spot-checked (…, 1559-1561, …, 1700-1724, 1803, …) and are right"; Opus lists the drift above. Resolved for Opus (verified, see the list). Fable also gives S at 1559 and P̂ at 1561 in its own items 22-23; they are 1558 and 1560.

### E (M5d, M5e; commit ad8a89d)

**Alignment.** Opus 17 items, Fable 26. Fable splits O-E1 into F-2/F-3, O-E4 into F-6/F-7, O-E5 into F-8/F-9, O-E7 into F-11/F-12, O-E8 into F-13/F-14, O-E9 into F-15/F-16, O-E10 into F-17/F-18, O-E12 into F-20/F-21; O-E15 is F-1; Fable F-24 (deviations) is spread over Opus's items.

**Verdicts.** 13 of 17 agree. Differences: O-E2 vs F-4 (`MkExt_eq_Mk` carries `ZetaRHBounds`: Opus taste under HOLDS, Fable HWMP); O-E9 vs F-15 (Opus HWMP for the `Aloc` header wording); O-E10 vs F-17/F-18 (Opus HWMP: `Mstar` is the paper's 𝓜* only for admissible P); O-E16 vs F-25 (Opus HWMP for line numbers, Fable HOLDS).

**Raised by both.** `MkExt_eq_Mk` does not need `ZetaRHBounds`. The holomorphy clause of lem:Ssum(a) is formalised variable by variable; joint holomorphy is immediate (finite sum of cpow minus a polynomial) and unused. Both verified the `Aloc` identity with the paper's local factor (Opus by hand, Fable in Lean).

**Opus only.**
1. Line cites in PAPER1-M5d.md:31,32,42,43 and the docstrings S5TwistDefs.lean:3,34, S5TrivialPrep.lean:8,12,69,140. S (line numbers). Verified that the cited ranges are off; but Opus's proposed correction for the "so that" clause (1638-1640) is itself off: the Φ_κ display is 1636-1638 (definition 1634-1639), the "so that" clause 1640-1642, |𝓜_κ| ≪ L⁴ 1803-1805, Cauchy's formula 1806-1808 (verified).
2. PAPER1-M5e.md:66 lists `thm_cont_of_pointwise_sct` under "Unconditional" while saying in the same parenthesis that it carries `ZetaRHBounds`; the signature takes `hZ` (S5Cont.lean:273). S (record misstates a hypothesis). Verified.
3. S5SsumADefs.lean:16-17 header ("times the factor p^{−c}-correction coming from J_c") reads as if `Aloc` differed from the paper's factor. C. Verified wording.
4. PAPER1-M5e.md:170 (Deviation 5): "(eq:Mstar0) … does not need P(1) = 1" is true of the Lean closed form, but `Mstar` is the paper's 𝓜* only for admissible P (the paper's quotient gives 𝓜*(0,0) = P(1)² − P(0)² + J/θ). S (record, minor). Verified by hand.

**Fable only.**
1. `thm_cont`: only ε < min(1/2−θ,1/4)/3 gives a non-trivial error; say so. C.
2. PAPER1-M5d.md could point forward to M5e's `lemTrivial`. C.
3. `Mk` docstring cites 1643-1647, "the display is at 1645-1647 (1643-1644 are the sentence on Φ_κ(0,0,t))". FA. Verified: 1643 is "for α+β ≠ 0," (part of the definition), 1644 opens the display; the Φ_κ(0,0,t) sentence is 1640-1642. The docstring is right.
4. `lemTrivial` carries `hP0` though the range |t| > q does not need it; cite `lemTrivial_large_t` there. C.
5. `XK_sub_exp_le_sxa` docstring: note the additive form equals the paper's multiplicative one. C.

**What was run.** Opus: pp on 33 statements and 11 definitions, `#print axioms` on all 350 theorem names of the 32 files, 3 consumer tests (`thm_cont` to the coefficient 1/2 + 3θI₂ of thm:moments, `lemMstar` with `Mstar_zero_smd`, `Mk` at (0,0)), two `rfl` checks. Fable: 16 `#check` and 18 `#print` with pp, 39 `#print axioms`, 3 consumer tests plus a junk probe, 3 further tests (`lemTrivial` from `q.Prime` alone, continuity of `MkExt` at α+β = 0, `thm_twisted` at β = −α), the `Aloc` identity proved in Lean. Not checked: both the proofs, the step RH ⇒ `ZetaRHBounds`, the earlier definitions; Opus also the Lean derivation of `MomentsInput.moments` from `thm_cont` (argued on paper) and the 14 private theorems; Fable also integrability behind `MkExt` and multipliability behind `Afun`.

**Contradiction.** Fable's records item (F-25) accepts the M5d line numbers, Opus lists them as off. Resolved for Opus, with the correction to Opus's own proposed range noted above.

### F (M7; commit ce388d2)

**Alignment.** Opus 25 items, Fable 17. O-5 and O-6 (`ZetaRHBounds`, `LindelofBounds`) are F-14; O-4 (`hS`) and O-7 (the field's hypotheses) are discussed inside F-1/F-2; O-13, O-17, O-19, O-20, O-24, O-25 have no Fable row (Fable checked axioms only for the internal lemmas and parens inside F-1).

**Verdicts.** 15 of 17 aligned pairs agree. Differences: O-9 vs F-5 (Fable HWMP for the β₂ line number), O-18 vs F-12 (Fable HWMP for the 2104/2105 line number).

**Raised by both.** PAPER1-M7.md does not mention M7Final.lean and its "What is left" is stale (verified: PAPER1-M7.md:150 ff., 152). PAPER1-M7.md:37 attributes the renaming of ε and the exponents 1+13ε, 1/2+7ε to the paper; they are the Lean `propNonprincipal`'s (verified against TeX 1041). The unused `hT` (and stronger-than-needed `hq`, `hχ`) in the two M7R1Shift lemmas. `lemR1_M7` is weaker than the paper's lem:R1 in its second error term and must be cited at proof level. Both agree with the record that the paper's 352-353 sentence is not an error.

**Opus only.**
1. PAPER1-M7.md:1 status line ("Not committed") is stale. S (record). Verified.
2. "Theorem 1.1 from ZetaRHBounds and LindelofBounds alone" should be read with `ZetaRHBounds` containing RH. C. Superseded by M8.
3. Paper 352-353: "so that e^{c/σ²} = q^{c/ω²}" attaches an identity to a condition it does not need; a wording nit for a later revision. C (taste; Fable judges the sentence correct as a whole).

**Fable only.**
1. β₂ := Λ*log*b is TeX line 2041; M7R1Defs.lean:28 says 2040, PAPER1-M7.md:83 and the review list at 163 say 2039-2040. S (line numbers). Verified.
2. e^{1/σ²} = q^{1/ω²} in the proof of Theorem 7.2 is TeX line 2105; M7Asymp.lean:4,18 and PAPER1-M7.md:90,147 say 2104. S (line numbers). Verified.
3. M7Moments.lean:6 says `ScalingConclusion` is "the one statement of Section 4.5 not yet proved"; stale after `scalingConclusion_holds`. S (misstatement in a file header). Verified.
4. PAPER1-M7.md statement table (line 82): the first error term is the paper's relative error only in the window. C. Not verified at the line (plausible; the docstring is accurate).

**What was run.** Opus: `#print axioms` on all 76 public theorems plus `theorem11_of_moments`; a MetaM check that the type of `moments_M7` after its three hypotheses is syntactically equal (`Expr ==`) to `MomentsInput.moments`, and that to `Paper1InputsRest3.moments`; pp on 12 objects; 4 consumer tests (`(DirichletLZerosOnLine → ZetaRHBounds) → LindelofBounds → Theorem11`, `hS` discharged by `scalingConclusion_holds`, positivity of the scale (q−2)·mw eventually, the window eventually nonempty); `lake build --no-build`. Fable: 20 + 76 `#print axioms`, pp and `#print` of the definitions, 2 consumer examples (`MomentsInput` from `moments_M7`, `theorem11_of_RHbounds` to `Theorem11Conclusion`), greps, line and file counts. Not checked: both the upstream inputs' own fidelity, the private helpers, Titchmarsh from the book; Fable also the internal absorption lemmas (axioms only), which Opus spot-checked.

**Contradiction.** None on fact. Fable item 13's sentence "stronger than the paper's admissibility, so the theorems assuming it are not weakened by this choice" is confused (theorems assuming a stronger hypothesis are weaker); in context it means that `eventually_admissible_M7` proves the stronger property, so the final theorem loses nothing. Comparer's reading; no effect.

### G (M8; commit 01a2cb1)

**Alignment.** Opus 23 items, Fable 15. Fable merges O-1 and O-10 into F-7, O-2 and O-13/14/15 into F-9, O-3 and O-8 into F-5; O-19 is inside F-7; O-22, O-23 have no Fable rows.

**Verdicts.** 12 of 15 aligned rows agree. Differences: F-7 (`lindelofBounds_holds`, Fable HWMP for the S4Lindelof documentation; Opus O-1/O-10 HOLDS with the same point as a documentation item); F-10 (`zetaRHBounds_of_GRH`, Fable HOLDS; Opus O-16 HWMP for the ZetaRH.lean header, which Fable puts under F-9); F-13 (`momentsInput_of_GRH_M8`, Opus HWMP, Fable HOLDS).

**Raised by both.** ZetaRH.lean:27-31 still says the step RH ⇒ `ZetaRHBounds` "is not formalised" and "a capstone … would have to prove Titchmarsh §14.2", contradicting the pointer at lines 20-21 (verified). The S4Lindelof.lean documentation still describes the structure as carried and the imprimitive reduction as the route (Opus: docstring line 53; Fable: header 34-39; verified). PAPER1-M8.md's status paragraph and paper-findings bullet (line 110) predate the coordinator's comment edits. Both checked the paper's constant 10 at line 949 by hand and found it right (Opus with N = K(|t|+1) gets exactly 10; Fable with N = 4K(|t|+1) gets 8.5; the two computations are compatible).

**Opus only.**
1. `MomentsInput` is provable with no hypothesis after M8 (by cases on `RiemannHypothesisStrip`: if false, every clause of the field is vacuous because the field assumes it; if true, use M8), so the outer hypothesis of `momentsInput_of_GRH_M8` is superfluous and the M3c "trust boundary" structure is a theorem. S (changes what the structure means; no statement is wrong). Verified in Lean here (compare-scratch/T5.lean compiles, together with `RiemannHypothesisStrip → MomentsInput`).
2. `ZetaRHBounds` is equivalent to `RiemannHypothesisStrip` (T6 together with `zetaRHBounds_of_RHStrip_M8`). S (worth recording: the structure is neither too strong nor too weak). Not verified here (Opus reports the test compiled).

**Fable only.**
1. `inv_bounded_low_M8` docstring (M8Zeta.lean, before line 323) should say that the compact set includes s = 1 and the bound is transferred to (ζ s)⁻¹ only off s = 1. C.
2. PAPER1-M8.md:109 "went through as written" is loose: Deviation 2 replaces an input. C. Verified wording.
3. Mark `zetaRHBounds_of_riemannHypothesis_M8` as auxiliary (not on the path of `theorem11_M8`). C.
4. The `ZetaRHBounds` structure docstring (ZetaRH.lean:66-68, "Not proved here") is stale too, beyond the header. S (misstatement in a file). Verified.

**What was run.** Opus: `lake build --no-build ZetaGap.Paper1.M8Final`, recompilation of the five M8 files from source with `lake env lean`, 21 `#print axioms`, pp of every main statement, 8 consumer/vacuity tests (T1 GRH ⇒ the per-ψ nonvanishing, T2 the GRH form of lem:lindelof, T3 the primitive form, T4, T5, T6 as above, T7 `riemannZeta 1 ≠ 0`, T8 `theorem11_M8 h`). Fable: 16 `#print axioms`, 7 `#print`, pp on 9 statements, 3 consumer tests of `theorem11_M8`, GRH ⇒ the per-ψ nonvanishing (imprimitive included), a consumer of `lindelof_core_M8`. Not checked: both Titchmarsh from the book, `Theorem11Conclusion`'s fidelity (group M1), grh-lean's GRH; Fable also the Mathlib theorems used in proofs.

**Contradiction.** None on fact. Both place the paper's sentence "the discs used in that proof do not contain s = 1" slightly wrong (Opus 1094-1095, Fable 1095-1096); it is on line 1097 (verified). Neither cites it in a record, so nothing to fix.

## Action items

Every point from either set that should lead to a change, with file and line at HEAD (unchanged since the reviewed commits). "S"/"C" as above; source O = Opus, F = Fable, O+F = both. Items marked "optional" are suggestions that no rule requires. No item requires a change to a Lean statement, and none to the paper.

Record corrections:
1. Admissible c₂ = 600 caveat (S, O+F). PAPER1-M6a-completion.md:27,38; PAPER1-M6b.md:43,116; PAPER1-M6c.md:56 (and the Admissible mentions in the table, lines 48, 52); PAPER1-M6d.md:57,101. One sentence: Lean's `Admissible` uses c₂ = 600 (paper ≈ 29.3), so the theorems assuming it are weaker than the paper on σ ∈ (1/2400, ≈1/117], a range the standing σ = ωL^{−1/2} never enters (WeightTail.lean:300-303).
2. PAPER1-M6c.md:56 "Nothing is weaker than the paper." → add "except y ≥ 2 (Deviation 4) and the inherited `Admissible`" (S, O).
3. PAPER1-M6a-completion.md:15,33,105: "line 806" → 805 for "I = I_ν"; line 105 "line 807" → 805-806 for the permutation (S, O).
4. PAPER1-M6a.md:28: the two `Gamma…` names resolve and print the standard three axioms; 87 of 87 (S, O+F).
5. PAPER1-M6d.md:110 (Paper findings): add the presentation remark that "F₁ = 0 otherwise" (TeX 1115-1116) is not the series value for primes p ∣ k' (log p), harmless since (l,k') = 1 (S, O+F).
6. Stale status lines "Not committed …; not yet reviewed by anyone": PAPER1-M6e.md:1, PAPER1-M6f.md:1, PAPER1-M7.md:1 (S, O).
7. PAPER1-M6e.md:41: `GfEu_hasProd` "exact" → "a sufficient condition for absolute convergence of 𝒢_f; sufficient for every use" (S, O+F).
8. PAPER1-M6e.md:108 (Deviation 3) and S4Principal.lean:34-35: the paper's second error constant is not absolute; by the convention at TeX 360-361 it may depend on θ and P, so the Lean dependence on θ, P is not a weakening (the dependence on i remains a declared deviation) (S, O; the paper itself needs no change, comparer's judgement).
9. PAPER1-M6e.md:45 and :53, wording of the |Z_p| and `GfEu_f1_eq` rows (C, F).
10. PAPER1-M5b.md:13,30: P̂ is line 1560, not 1561 (S, O).
11. PAPER1-M5c.md: :13,29,151,156 "1803" → 1805 (or 1803-1805 where the 𝓜_κ bound is meant); :32 "1712-1713" → 1716-1717; :33 "1713-1716" → 1709-1710 and 1717-1719; :14,30 "1716-1724" → 1719-1725; :155 "1590" → 1591 (S, O).
12. PAPER1-M5c.md:153: "is the convexity bound" → "follows from the convexity bound" (S, O).
13. PAPER1-M5d.md:31 "1638-1642" → 1634-1639 (display 1636-1638); :32 "1642-1644" → 1640-1642; :42 "1802-1803" → 1803-1805; :43 "1803-1806" → 1806-1808 (S, O; corrected ranges verified here, Opus's proposed 1638-1640 for :32 is wrong).
14. PAPER1-M5e.md:66: move `thm_cont_of_pointwise_sct` from "Unconditional" to the `ZetaRHBounds` bullet (S, O).
15. PAPER1-M5e.md:170 (Deviation 5): add that `Mstar` is the paper's 𝓜* only for admissible P and that `lemMstar` assumes `AdmissibleP` (S, O).
16. PAPER1-M7.md: mention M7Final.lean (`theorem11_of_RHbounds`, `momentsInput_of_RHbounds`) and update "What is left" (line 150 ff.) (S, O+F); line 37, the ε renaming and the exponents 1+13ε, 1/2+7ε belong to Lean's `propNonprincipal`, not the paper (S, O+F); lines 83 and 163 "2039-2040" → 2039-2041 (S, F); lines 90 and 147 "2104" → 2105 (S, F); line 82, "in the window" for the first error term (C, F).
17. PAPER1-M8.md: the status paragraph (line 1) and line 110 predate the comment edits to ZetaRH.lean and S4Lindelof.lean (S, O+F); line 109 "went through as written" → "with the replacement of the σ ≥ 1+η input (Deviation 2)" (C, F); record that `MomentsInput` is now provable with no hypothesis and that `ZetaRHBounds` ⇔ `RiemannHypothesisStrip` (S, O; the first verified here).

Lean documentation fixes (comments and docstrings only):
18. ZetaRH.lean:27-31 (the step "is not formalised", "a capstone … would have to prove Titchmarsh §14.2") and :66-68 ("Not proved here"): rewrite to point to M8Zeta.lean (S, O+F).
19. S4Lindelof.lean:34-39 (truth paragraph describing the imprimitive reduction) and :53 ("Carried as a hypothesis"): point to `lindelofBounds_holds` (S, O+F).
20. Residues.lean:22-29: Q₂^{(0)} for general P is `Q2_zero` (S4PropQ.lean:266), and `lam_eq_of_Q2` is consumed in M7 (S, F).
21. M7Moments.lean:6: `ScalingConclusion` is proved (`scalingConclusion_holds`) (S, F).
22. M7R1Defs.lean:28 "line 2040" → 2041; M7Asymp.lean:4,18 "line 2104" → 2105 (S, F).
23. S4Eprime.lean:53 and S4Split.lean:155,157,167 "line 806" → 805; S4Split.lean:179,194 "806-807" → 805-806 (S, O).
24. S5BMellin.lean:3,6,25 (1561 → 1560), S5Remaining.lean:3,123 (1716-1724 → 1719-1725), S5SsumTrivial.lean:3,123 (1803 → 1805), S5TwistDefs.lean:3,34 (1638-1642 → 1634-1639), S5TrivialPrep.lean:8,69 (1642-1644 → 1640-1642), :12,140 (1802-1803 → 1803-1805) (S; the M5d ones O, the M5c ones found here).
25. S4Eprime.lean:17 (header) and the docstrings of `Eprime_le` (before :378) and `column_eq_lineInt` (S4ColumnMellin.lean:275): the `Admissible` caveat of item 1 (S, O+F); `Eprime_le` also: the coefficient hypothesis forces a(0) = a(1) = 0 (S, O).
26. S4ColumnMellin.lean:32-33 (`Apsi`): a `tsum`, the paper's A only where the series converges, not the continuation of prop:Anu (`A1cont`) (C, O+F).
27. S5SsumADefs.lean:16-17: the `Aloc` bullet should state the identity with the paper's local factor (C, O).
28. S4Principal.lean:34-35: see item 8.
29. Optional docstring notes (C): `deltaKD` for K ∣ k (S4Delta.lean:42, F); `tsum_tail_le` summability pointer (O); `lemDnu_bound` y ≥ 2 also for ν = 1 (S4DnuBound.lean:313, O); `F1z` beside its definition (S4DnuDefs.lean:54, O+F); `ZetaRHBounds.compact_bounds` includes j = 0 (O); `MkExt_eq_Mk` does not need RH (O+F); `thm_cont` small ε (F); `XK_sub_exp_le_sxa` additive form (F); `inv_bounded_low_M8` and the point s = 1 (M8Zeta.lean before :323, F); `Ap1Eu_point` is the p ≠ q formula (F); `momentsInput_of_GRH_M8` (M8Final.lean:21) and `MomentsInput` (MomentsInput.lean:27-29): the structure is provable outright after M8 (O).

Missing named lemmas (all optional; no consumer is blocked):
30. `qb_exists`: for q prime and y < q, an inverse of q modulo every k ≤ y (both built it in scratch; M7 has `exists_qbar_M7` for its own use) (O+F).
31. Integrability of `Dker` on Re u = 1 (O+F); integrability of `Iexact`'s integrand on Re s = 3/2 (F); joint holomorphy of the lem:Ssum(a) error term (O+F); independence of `Enu` from the choice of `qb` (F).
32. Optional cleanups (taste): drop `ZetaRHBounds` from `exists_zetaReg_local` and `MkExt_eq_Mk` (O+F); the redundant `2 ≤ K` beside `ψ ≠ 1` (F); the unused radius hypotheses of `lineInt_sub_eq_resCirc` and the unused `hT` in M7R1Shift (O+F).

Not recommended (comparer's judgement): changing the paper at 1293/1335 to O_P (the convention at 360-361 covers it); changing PAPER1-M6e.md:47 (the "stronger" label is defensible against the statement of prop:euler); the paper's 352-353 sentence (taste).

## Caveats

* Bias: this comparison was written by an Opus model about a comparison between an Opus and a Fable review. The comparer may read Opus's phrasing as clearer or weigh Opus's kind of finding (record bookkeeping) more than Fable's (docstring suggestions). To limit this, every disputed fact was checked against the TeX, the file or Lean, and the classifications that rest on judgement are marked as such; the reader should still discount accordingly.
* Timing and prompt: the Opus reviews were written on 12 December 2026, the Fable reviews on 16 December 2026, four days later (the protocol's title still says Monday 14 December). The prompt wording was identical apart from the worktree and output paths (protocol line 40: the fourteen prompts hash the same after normalisation). The Fable run had a fresh worktree and an unreadable sealed Opus directory; that the sealing held is taken from the protocol and WORKLOG, not re-verified here. Between the runs the repository moved on (M7, M8, the comment edits), but each review worked on its pinned commit.
* The Opus reviewers were earlier Opus subagents, not this agent; the comparer had no access to their scratch outputs or to Fable's, only to the written reviews. Counts of tests and axioms are taken from the reviews' status paragraphs and may be off by a few where a review describes a file loosely.
* Item alignment, the HOLDS/HWMP threshold and the substantive/cosmetic split are judgements. The task's definition counts every wrong line number as substantive, which inflates the substantive counts of whichever reviewer checks line numbers more closely (here Opus in D and E, Fable in F); without line numbers Opus has 12 substantive unique points and Fable 3.
* Only selected points were verified. Unverified points are labelled; some of them (Opus's T6 equivalence, Fable's ∃ K without 0 ≤ K) rest on the reviewer's report.
* `PAPER1-TOP-HOSTILE-FABLE.md` (Fable's review of the top-level statement) has no Opus counterpart and is outside this comparison.
