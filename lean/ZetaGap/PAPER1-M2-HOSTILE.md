Status: 2026-12-10 21:07 CET, hostile statement-fidelity review of commit ea18bc0 (paper 1, Lean milestone M2), by Claude (Fable subagent) for Fredrik. Read-only: no file of the milestone was changed. Proofs were not re-verified (kernel-checked; axioms re-confirmed in a scratch file: `theorem11_of_rest` depends on [propext, Classical.choice, Quot.sound] only). This review compares the two new trusted statements and the new definitions with the TeX of `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition; line numbers refer to it) and checks the trust boundary and the record `PAPER1-M2.md`. One scratch file (`m2-hostile/Check.lean`, outside the repo) was used to confirm two junk readings and the parse of the error term.

# Paper 1, M2: hostile review of statement fidelity and trust boundary

## Verdicts

| Item | Verdict |
| --- | --- |
| 1. `Section6Inputs` (`win_sum`, `wout_sum`) vs Corollary 6.3(a),(b) and Proposition 6.1 | HOLDS |
| 2. The definitions (`Win`, `Wout`, `mWin`, `mWout`, `deltaSigma`, `gaussMass`, `gaussR`, `wR`, `zeroSum`) | HOLDS WITH MINOR POINTS |
| 3. `Paper1InputsRest`, `theorem11_of_rest`; Statement/Inputs/Assembly unchanged | HOLDS |
| 4. The record `PAPER1-M2.md` | HOLDS WITH MINOR POINTS |

Nothing found makes `theorem11_of_rest` vacuous or weaker than Theorem 1.1; nothing in `Section6Inputs` is stronger than what the paper proves, false, or the conclusion in disguise. The two fields are implied by Corollary 6.3 restricted to moduli with every zero on the line, which is exactly how the proof of Theorem 7.6 (lines 2199-2202) uses the corollary; the M1 finding (tail/count_upper needed `ZerosOnLineMod q`) is respected one level down. All findings below are documentation points.

## 1. `Section6Inputs` (Section6Inputs.lean:46-81)

### `win_sum` (lines 58-66) against Corollary 6.3(a), first clause (lines 1969-1972), and Proposition 6.1 (line 1890)

* Hypotheses. `1 ≤ A`, `0 < T₀` (standing assumptions, line 346); `q.Prime` (line 66); `Q₀ ≤ q` ("for q ≥ q₀", line 1968); `InWindow A T₀ q T` = T₀ ≤ T ≤ (log q)^A (line 350); `ZerosOnLineMod q` (added hypothesis, see below). Nothing the paper has is missing; nothing the paper lacks is assumed except the on-line hypothesis, which only weakens the field.
* Constants and thresholds. `∃ C ≥ 0, ∃ Q₀` after `∀ A T₀` and before `∀ q, ∀ T`: C and Q₀ may depend on A and T₀ only, uniform in q and T. The paper: "Implied constants and q₀ depend at most on θ, P, A and T₀" (lines 359-361); W_in does not involve θ, P. Equivalent.
* The sum. `∑ χ ∈ nonprincipal q, zeroSum χ (Win σ T δ_σ)` with `zeroSum χ W = ∑' ρ : zerosStrip χ, m_ρ W(Im ρ)`: the paper's Σ_{χ≠χ₀} Σ_ρ (with multiplicity, Prop. 6.1 lines 1883-1884) of W̃_in(ρ). Under `ZerosOnLineMod q` every ρ ∈ zerosStrip χ is 1/2 + iγ, W̃_in(ρ) = W_in((ρ−1/2)/i) = W_in(γ), and the entire W_in restricted to ℝ is the Lean `Win` (item 2). Exact.
* The main term and errors. Paper: (q−2)𝔪(W_in)L(1 + O(log(T+2)/L)) + O((1+T)q^{1/(4ω²)}L²). Lean: |Σ − (q−2)𝔪L| ≤ C((q−2)𝔪 log(T+2) + (1+T)q^{1/(4ω²)}L²). The rewrite (q−2)𝔪L·O(log(T+2)/L) = O((q−2)𝔪 log(T+2)) is exact (𝔪(W_in) ≥ 0 by `mWin_nonneg`, L > 0); one C for both error terms is the maximum of the paper's two. The parse `(q:ℝ) ^ (1 / (4 * omega q ^ 2))` is q^{1/(4ω²)} with ω = `omega q` (confirmed by `#check`); ω ≥ 3, so no division by zero.
* Summability clause. "the series converging absolutely" is Proposition 6.1 (line 1890) for a weight satisfying (H); the proof of Corollary 6.3(a) (lines 1988-1994) supplies (H) for W_in once σ ≤ 1/2, i.e. for q ≥ q₀. Under the on-line hypothesis the terms are m_ρ W_in(γ) ≥ 0, and absolute convergence of the paper's series is `Summable` of the Lean family over `zerosStrip χ`. Not stronger.
* Weaker than the paper: yes, strictly (the paper's statement is "without hypothesis on the zeros", line 1968; the field assumes form (1)). Also slightly weaker than needed: `ZerosOnLineMod q` covers the principal character too; harmless, the capstone supplies it for all χ.

### `wout_sum` (lines 74-81) against Corollary 6.3(b), first clause (lines 1976-1978)

* Same hypotheses, constants, thresholds and sum as above; one-sided inequality as in the paper.
* b' = 1. The Lean `Wout` is the paper's W_out/b' and `mWout` is 𝔪(W_out)/b'. The paper's bound divided by b' reads Σ_χ Σ_ρ W̃_out(ρ)/b' ≤ (q−2)(𝔪(W_out)/b')(L + log(T+3) + 8) + O(σq^{1/(16ω²)}L²)/b'. This is legitimate because b' = max(4(1+c₂), 2√π b₂) ≥ 4 is a fixed absolute constant and the error E(w) of Proposition 6.2 is linear in β_w (lines 1911-1912), hence in b'. So the field is the paper's statement divided by a positive absolute constant, with the O-constant absorbed: implied, not stronger. `mWout σ T = σ/π` (`mWout_eq`) matches 𝔪(W_out) = b'σ/π at b' = 1.
* Weaker than the paper: yes, strictly, by the on-line hypothesis.

### Consumption, disguise, satisfiability

* `count_upper_holds` uses `win_sum` through `N_le_zeroSum` (N(T,χ) ≤ Σ m_ρ W_in(γ), from W_in ≥ 1 on [−T,T], `one_le_Win`) and `win_mass_holds`; `tail_holds` uses `wout_sum` through `Wtail_le_zeroSum` with the proved constant b' = 9600√π of `w_le_Wout_holds` and `wout_mass_holds`. The Lean b' and the paper's b' differ; both are absolute and only the o(1) form is consumed. The fields are not the conclusion in disguise: they are statements about the family sums of two auxiliary weights and say nothing about simple zeros or about w.
* Joint satisfiability. Each field is a true statement (Corollary 6.3 as the paper proves it, plus GRH, which is a theorem via grh-lean, discharges the added hypothesis); the five fields of `Paper1InputsRest` are the M1 fields found true in PAPER1-M1-HOSTILE.md §3. Independent true statements are jointly satisfiable, so `theorem11_of_rest` is not vacuous.

Counter-readings tried and rejected: (i) Q₀ chosen so small that σ(q) ≥ 1 makes `Win` junk (= 0) and the field false or trivial — Q₀ is existential, chosen by the prover, and the fields are only claimed for q ≥ Q₀; (ii) C allowed to depend on T — excluded by binder order; (iii) the division by b' hides a non-linear dependence — refuted at lines 1911-1912 and 2008-2016 (c_w, β_w both proportional to b'); (iv) the summability clause asks more than Prop. 6.1 — it asks exactly absolute convergence with multiplicity.

No finding.

## 2. The definitions (Section6Defs.lean)

Checked against lines 231 (G_σ), 1962-1967 (δ_σ, W_in, W_out, 𝔪(W)), Definition 2.2 (lines 229-242) and Lemma 2.3(a) (line 256).

* `gaussR σ v = (σ√π)^{-1} e^{−v²/σ²}` (line 35-37): line 231. `Gauss_ofReal` ties it to the complex `Gauss` of Defs.lean.
* `deltaSigma σ = σ √(log(1/σ))` (line 62): line 1962.
* `gaussMass σ δ = ∫_{−δ}^{δ} G_σ` (line 68) for 1 − erfc(δ/σ): erfc(δ/σ) = (2/√π)∫_{δ/σ}^∞ e^{−s²} ds = ∫_{|v|>δ} G_σ and ∫_ℝ G_σ = 1 (`integral_gaussR`), so the identity is exact for σ > 0, δ ≥ 0.
* `Win σ T δ t` (line 79-80): ∫_{−(T+δ)}^{T+δ} G_σ(t−u) du / gaussMass: line 1965-1966 with δ = δ_σ. `Wout σ T t` (line 83-85): ∫_T^{T+σ} + ∫_{−T−σ}^{−T} of G_{2σ}(t−u): line 1967 without b', for T ≥ 0 (the two intervals are then the set {T ≤ |u| ≤ T+σ}).
* `mWin`, `mWout` (lines 88, 91): (2π)^{-1}∫_ℝ W, line 1968. Bochner integrals; integrability is proved (`integrable_intervalConv`), so no junk on the paper's range.
* `wR σ T t = Re w(t)` with `w_ofReal` showing w(t) is real for real t (line 142-143): Lemma 2.3(a). `wR_pos` for 0 < σ, T > 0 is the positivity clause; the field `weight_pos` additionally assumed σ ≤ 1, which the theorem does not need (weaker hypothesis, fine).
* `zeroSum χ W = ∑' ρ : zerosStrip χ, (mult χ ρ : ℝ) * W ρ.1.im` (line 182-183): the paper's Σ_ρ W(γ) with multiplicity over the zeros in the open strip; `mult` and `zerosStrip` are the M1 objects (reviewed there). A non-summable family gives tsum 0; in both fields summability is asserted in the same conjunction, so the junk value cannot make the bound easier.

Minor points (documentation, no effect on any field):

* M2-D1. Section6Defs.lean:18-19 says b' "enters only in `Section6Inputs.w_le_Wout`", and Section6Compare.lean:21 says "This discharges the field `w_le_Wout` of `Section6Inputs`". No such field exists in the committed structure (it was removed during the session; the record says so at PAPER1-M2.md:149). Counter-reading: a reader auditing the trust boundary looks for a third field. Fix: "enters only in the theorem `w_le_Wout_holds` (Section6Compare.lean)" and "This proves what was a field of `Section6Inputs` during the session, now the theorem `w_le_Wout_holds`".
* M2-D2. Junk range. For σ ≥ 1, `deltaSigma σ = 0` (√ of a non-positive number), `gaussMass σ 0 = 0`, `Win σ T 0 t = 0` and `mWin = 0` (confirmed: `deltaSigma 1 = 0`, `Win 1 T (deltaSigma 1) t = 0` by `simp`). For T < 0, `Wout` is not the paper's set integral (the two intervals overlap or are reversed). The paper's objects are therefore reproduced on 0 < σ < 1, T > 0, which contains every use (q ≥ Q₀ forces σ ≤ 1/2; T ≥ T₀ > 0). The record notes the σ side (PAPER1-M2.md:156) but not the T side. Fix: one sentence in the Section6Defs header: "the definitions agree with the paper's for 0 < σ < 1 and T ≥ 0; outside that range they take junk values that no field or theorem relies on".

## 3. `Paper1InputsRest` and `theorem11_of_rest` (Rest.lean)

* `Paper1InputsRest` has the five fields `weight_le`, `mw_asymp`, `moments_summable`, `moments`, `simple_form`. Their statements are character-for-character identical to the corresponding fields of `Paper1Inputs` (Inputs.lean:42-105): a diff of the code lines with docstrings stripped is empty. Both directions `inputs_of_rest`, `rest_of_inputs` elaborate by direct field transfer, which would fail on any type mismatch. The removed fields are exactly `weight_pos`, `tail`, `count_upper`, supplied by `weight_pos_holds`, `tail_holds H6`, `count_upper_holds H6`, whose stated types (ZeroCounts.lean:205-209, 359-364) are the field types verbatim.
* `theorem11_of_rest : Section6Inputs → Paper1InputsRest → Theorem11` (checked with `#check`), where `Theorem11` is Statement.lean's constant. `git diff fc773a1 ea18bc0` is empty for Statement.lean, Inputs.lean, Assembly.lean, Defs.lean, GRHBridge.lean, GRHStatements.lean; the commit adds only the seven new files, seven import lines and a header paragraph in `ZetaGap/Paper1.lean`, PAPER1-M2.md and a WORKLOG entry.
* Trust boundary after M2: `Paper1InputsRest` (5) + `Section6Inputs` (2) = 7 named Prop fields, as the WORKLOG entry says. The header of Rest.lean describes this accurately.

No finding.

## 4. The record `PAPER1-M2.md`

Checked every factual claim that can be checked from the repository.

* Counts: 72 theorems and 12 definitions/structures in the seven files (grep: 4+8+15+22+0+16+7 = 72; 12 `def`/`structure` lines). Correct.
* "WEAKER" for both fields (lines 146-147, 155): correct, as shown in item 1. "W_out here is the paper's W_out/b'" (line 142): correct. "𝔪(W_out) = σ/π (b' = 1)" via `mWout_eq` for all σ > 0 and T (line 112, 160): correct (the length of the two intervals is 2σ regardless of T). "`mWin_sub_le` ... C = 2, σ ≤ 1/2" (lines 111, 135): verified by hand: 𝔪(W_in) − T/π = (δ_σ + T·e)/(π(1−e)) with e = 1 − gaussMass ≤ e^{−δ_σ²/σ²} = σ ≤ 1/2 (lines 1987, 298 of the paper), so 0 ≤ 𝔪 − T/π ≤ 2(T/π)(δ_σ/T + σ). The constants b₂ = 1600, b' = 9600√π (lines 113, 157): match Section6Compare.lean:96, 139, 250, 304-305, and the near/far case arithmetic (Ψ(d) ≤ 1600 e^{−d²/(2σ²)}; far: ≤ 1600·2√π·window; near: Ψ(0) ≤ 1600 ≤ 1600·6√π·window) gives 9600√π as the worse of 3200√π and 9600√π. Correct.
* "Files changed outside the new files: `ZetaGap/Paper1.lean` only" (line 125): true of the Lean tree; the commit also touches WORKLOG.md and adds the record itself. Not misleading in context.
* Remark on line 2216 (record line 166): "W_out(t) ≥ b'∫_{d−σ}^{d} G_{2σ} is the first piece of W_out after v = t − u (u ∈ [T, T+σ] ↦ v ∈ [d−σ, d]); formalized as `Wout_ge_window`, which holds for every real t". For t > T and d = t − T the substitution is exactly as stated; `Wout_ge_window` (Section6Compare.lean:180-181) states ∫_{t−T−σ}^{t−T} G_{2σ} ≤ Wout σ T t for all t (second piece ≥ 0), and for t < −T the paper's d = |t| − T is reached through `Wout_even`. Accurate; it is a remark, not a correction of the paper, and the record does not present it as one.
* Remark on lines 1975/1979 (record line 167): "Line 1979 and the proof's 𝔪(W_in) formula (lines 2006-2007) need no hypothesis on q beyond σ > 0 (and σ ≤ 1/2 for the bound at line 1975)". For 𝔪(W_out) = b'σ/π (line 1979) this is right. For 2π𝔪(W_in) = 2(T+δ_σ)/(1 − erfc(δ_σ/σ)) (lines 2006-2007) the paper's formula needs 0 < σ < 1: at σ ≥ 1, δ_σ is undefined (or 0 at σ = 1) and the denominator is 1 − erfc(0) = 0. The Lean `mWin_eq` (Section6Mass.lean:118-119) is stated for σ > 0 and is true for σ ≥ 1 only through the junk reading 0 = 0 of M2-D2. Minor point M2-R1. Fix: "beyond 0 < σ < 1 for 𝔪(W_in) (δ_σ > 0), σ > 0 for 𝔪(W_out)".
* "No stop on any input" and the pricing paragraph (lines 171, 190): consistent with the files; the two remaining fields are indeed the explicit-formula content (Prop. 6.1, 6.2, Lemma 5.2(c), the Fourier side of (H')), none of which appears in the Lean tree.

## Summary of proposed changes (all optional, documentation only)

1. Section6Defs.lean:18-19 and Section6Compare.lean:21: replace the references to the non-existent field `Section6Inputs.w_le_Wout` by the theorem `w_le_Wout_holds` (M2-D1).
2. Section6Defs.lean header: state the range 0 < σ < 1, T ≥ 0 on which the definitions are the paper's (M2-D2).
3. PAPER1-M2.md:167: "beyond σ > 0" → "beyond 0 < σ < 1 (for 𝔪(W_in)) resp. σ > 0 (for 𝔪(W_out))" (M2-R1).

Nothing in `Section6Inputs` needs to change. The M1 requirement that no field be stronger than what the paper proves holds for both new fields, with the hypothesis form (1) placed exactly where the proof of Theorem 7.6 places it.
