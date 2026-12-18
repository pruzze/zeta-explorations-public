Status: 2026-12-12 07:43 CET, by Claude (Opus subagent, the M6a completion prover) for the coordinator. Completes milestone M6a after the Fable session recorded in `PAPER1-M6a.md` stopped at the usage limit. Not committed (the coordinator commits); not yet reviewed by anyone. No statement or definition of a committed file was changed. The new statements are candidates until a separate hostile statement review.

# Paper 1 in Lean 4, milestone M6a (completion): Proposition prop:Eprime, Lemmas lem:B and lem:C

Paper: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition, file at 87aa40d); line numbers refer to it and were recounted with awk for this record. Previous records: `PAPER1-M4d.md` (its plan defines M6a), `PAPER1-M6a.md` (the partial session: S4FunctionalEq, S4Exact, S4ExactSum, S4Coef, S4CoefSums, S4CoefTail).

## Files

| File | Lines | Theorems | Content |
| --- | --- | --- | --- |
| `ZetaGap/Paper1/S4Eprime.lean` (new; started by the Fable session, finished here) | 468 | 19 (+ 3 definitions `Eprime`, `Emaj`, `EC0`, `EC`) | Proposition prop:Eprime (lines 833-845) for a general coefficient and for a₁, a₂; the summability of the series in E'; Proposition prop:exact restated with E' named; SummableCoef for a₁, a₂ |
| `ZetaGap/Paper1/S4BC.lean` (new) | 136 | 7 | Lemmas lem:B (lines 753-767) and lem:C (lines 769-776) in the paper's terms, derived from M1's `sum_gaussSum_mul`, `sum_gaussSum_mul_neg`, `sum_gaussSum_mul_zero`, `e_mul_inv_eq` (CharacterSums.lean) |
| `ZetaGap/Paper1.lean` (umbrella) | +10 / −2 | – | two import lines (S4Eprime, S4BC); the M6a header sentence "S4Eprime ... is not imported" replaced by a paragraph for the completion |

Work done on the Fable session's `S4Eprime.lean`: the three build errors were fixed (line 308: the final step of `norm_inner_tsum_le` was stated as an equality, but the n ≤ X terms carry no factor e^{1/σ²}, so it is now an inequality through 1 ≤ e^{1/σ²}; line 357: a `nlinarith` for 1 ≤ kq(1+T) replaced by an explicit chain; line 396: a superfluous `ring` removed). Added: `summable_norm_Eprime_term` (the series in E' converges absolutely, so the `tsum` in `Eprime` is the paper's sum and not Lean's junk 0), `summableCoef_a1`, `summableCoef_a2` (the hypothesis of Proposition prop:exact for a = a_ν, line 805), and `omit [NeZero q] in` on six theorems (linter). No statement written by the Fable session was changed except the docstring-faithful repair of the internal step above; the main statements `Eprime_le`, `Eprime_a1_le`, `Eprime_a2_le`, `exact_formula_Eprime` and the definition `Eprime` are as the Fable session left them.

Lemmas lem:B and lem:C. The M4d plan lists them as M6a work, but both were already proved at M1 (`CharacterSums.lean`, under the names "Lemma 4.1" and "Lemma 4.2", in M1's conventions: residues in ZMod q, χ̄ = χ⁻¹, the right side as `ZMod.stdAddChar (n * k⁻¹)`), and the M6a session's `S4ExactSum.lean` uses those M1 theorems. `S4BC.lean` restates them as the paper states them and derives them from M1; it adds no new mathematics beyond the bridge k⁻¹ = k̄ in ZMod q and χ̄ = star χ = χ⁻¹ (Mathlib's `MulChar.star_eq_inv`).

## Statement table

| Paper (lines) | Lean name | Relation to the paper |
| --- | --- | --- |
| Lemma lem:B, case q ∤ n (753-759) | `lemB_of_not_dvd` | **exactly the paper's**: q prime (standing assumption, line 66), integers n, k with q ∤ n, q ∤ k and any integer k̄ with k k̄ ≡ 1 (mod q); Σ_{χ≠χ₀} τ(χ̄)χ(n)χ̄(k) = (q−1)e(n k̄/q) + 1 and the χ(−1) version = (q−1)e(−n k̄/q) + 1. χ̄ is `star χ` (pointwise complex conjugate), τ(χ̄) is `gaussSum (star χ) ZMod.stdAddChar`, χ(n) is χ at the residue of n, e is M1's `e x = exp(2πi x)` (line 182) |
| Lemma lem:B, case q ∣ n (760) | `lemB_of_dvd` | exactly the paper's (stronger: no hypothesis on k) |
| Lemma lem:B, both cases (753-761) | `lemB` | exactly the paper's: (q ∤ n → the two identities) ∧ (q ∣ n → both sums vanish), under q ∤ k, k k̄ ≡ 1 (mod q) |
| Lemma lem:C (769-772) | `lemC` | **exactly the paper's**, with the paper's implicit condition made explicit: k ≥ 1, (k,q) = 1, q q̄ ≡ 1 (mod k), and k k̄ ≡ 1 (mod q) (the k̄ of Lemma lem:B, line 755; the paper does not restate it); n any integer (the paper does not say what n is); q prime (standing). M1's `e_mul_inv_eq` is the same with 0 < q instead of q prime |
| Proposition prop:Eprime (833-835), general coefficient | `Eprime_le` | **stronger than the paper**: explicit constant. For q ≥ 3 prime, 0 < σ, 0 < T, σ admissible for T (the section's standing assumption, line 749), T ≤ q, y = q^θ < q, and any a : ℕ → ℂ with ‖a(n)‖ ≤ B τ₃(n) log³ n (B ≥ 0; this forces a(0) = a(1) = 0, since log 1 = 0 and Lean's log 0 = 0, which a₁, a₂ satisfy): ‖E'(a)‖ ≤ EC · B_P · B · e^{1/σ²} · y · (1+T)^{3/2} · L^5, EC = 4^5 · (24/π + 2·VC2·tailK·(2π)^{−3/2}), B_P = `Pbound P` (the bound |b(k)| ≤ B_P of M6a's S4Coef) |
| Proposition prop:Eprime for ν = 1 (833-835) | `Eprime_a1_le` | stronger (explicit): ‖E'₁‖ ≤ EC · B_P · e^{1/σ²} y (1+T)^{3/2} L^5, with a₁ = Λ*log cast to ℂ |
| Proposition prop:Eprime for ν = 2 (833-835) | `Eprime_a2_le` | stronger (explicit): ‖E'₂‖ ≤ EC · B_P² · e^{1/σ²} y (1+T)^{3/2} L^5, with a₂ = −Λ*log*log*b cast to ℂ; the paper's ≪_P covers B_P² |
| E'_ν, the second line of Proposition prop:exact (787-788, 810) | `Eprime θ P q σ T a` (definition) | the paper's: (1/q) Σ_{k ∈ [1, ⌊y⌋]} (b(k)/k) Σ'_{n} [(n,q) = 1] a(n)(V_+(n/kq) + V_−(n/kq)), real division n/(kq) (checked with `pp.parens`/`pp.coercions`) |
| (eq:split) with E' named (807-810) | `exact_formula_Eprime` | Proposition prop:exact (`exact_formula` of S4ExactSum, unchanged) with its second line folded into `Eprime`; definitional |
| the series in E' converges (implicit at 838) | `summable_norm_Eprime_term` | new: Σ_n ‖[(n,q)=1] a(n)(V_+ + V_−)(n/kq)‖ < ∞ for k ≥ 1, under the hypotheses of `Eprime_le` (without T ≤ q, y < q) |
| "with a = a_ν in Proposition prop:exact" (805) | `summableCoef_a1`, `summableCoef_a2` | new: Σ_n |a_ν(n)| n^{−3/2} < ∞, the hypothesis `SummableCoef` of `exact_formula`, from M6a's `summable_abs_a1_rpow`, `summable_abs_a2_rpow` |
| the proof's steps (837-844) | `norm_V_half_at`, `norm_V_three_halves_at` ((eq:Vbounds), line 521-524, at r = n/kq), `coefA_eq`, `coefB_eq` (the arithmetic of X = kq(1+T)), `Emaj`, `summable_Emaj`, `tsum_Emaj_le` (Lemma lem:coef applied to the two ranges), `norm_term_le_Emaj`, `norm_inner_tsum_le` (one k: ≤ EC0 · B · e^{1/σ²} T (1+T)^{1/2} kq (log X)^5), `log_X_le` (log X ≤ 4L for k < q, T ≤ q) | the paper's proof, step by step |
| χ̄ = conjugate character | `star_dirichletCharacter_eq_inv`, `star_dirichletCharacter_apply` | bridge: `star χ = χ⁻¹` and (star χ)(a) = conj χ(a) |
| e(n k̄/q) as an additive character | `stdAddChar_mul_inv_eq_e` | bridge: for q ∤ k, k k̄ ≡ 1 (mod q), stdAddChar(s · n k⁻¹) = e(s n k̄/q) for every integer s |

No statement is weaker than the paper's except through `Admissible`: Lean's `Admissible` (WeightTail.lean:300-303) uses the explicit c₂ = 600, larger than the paper's c₂ (about 29.3), so it is stronger than the paper's admissibility (Definition 2.2, lines 240-241) and the theorems assuming it are weaker than the paper's on σ ∈ (1/2400, about 1/117]; the standing σ = ωL^{−1/2} is admissible in Lean's sense for large q (`eventually_admissible_M7`), so the final theorem loses nothing. Otherwise, where Lean has extra hypotheses they are the paper's standing assumptions made explicit: q prime and q ≥ 3 (line 66), σ admissible for T (line 749), 0 < σ, 0 < T. (Corrected 17 December 2026 after the statement reviews; the first sentence read "No statement is weaker than the paper's.")

Junk values. `Eprime` contains a `tsum`; its summability is `summable_norm_Eprime_term`, so `Eprime_le` is not true by a junk 0 (the proof of `Eprime_le` itself goes through this summability: `norm_tsum_le_tsum_norm` and `tsum_le_tsum` with the summable majorant `Emaj`). Divisions: by q (prime), by k ≥ 1 (the sum is over `Icc 1 ⌊y⌋₊`), n/(kq) with k, q ≥ 1; at n = 0 the term is excluded by (n,q) = 1 for q prime. Real powers: (1+T)^{3/2} with 1+T > 0, (2π/(kq))^{−1/2}, n^{−1/2}, n^{−3/2} with positive bases for n ≥ 1 (n = 0 is excluded). `Real.log` at X = kq(1+T) ≥ 3 and at q ≥ 3. In S4BC every sum is finite and `e` is an exponential.

## Verification

Build (`lake build` in `lean/ZetaGap`, PATH with `~/.elan/bin`, toolchain and Mathlib pin unchanged):

```
Build completed successfully (8879 jobs).
```

The two new files build without errors or non-style warnings; the remaining warnings are the 100-character line lint (13 lines of S4Eprime.lean, none in S4BC.lean, as in the other Paper1 files; the umbrella's line 84 is pre-existing).

Greps (`grep -nE "sorry|admit|native_decide|^axiom" ZetaGap/Paper1/S4Eprime.lean ZetaGap/Paper1/S4BC.lean ZetaGap/Paper1.lean`): no output, exit status 1.

Axioms: a scratch file in the session scratchpad (outside the source tree) importing `ZetaGap.Paper1`, with `#print axioms` for every theorem of the two new files (names by `grep -oE "^theorem [^ ]+"`) and for `theorem11_of_moments`, run with `lake env lean`; all 27 lines are `[propext, Classical.choice, Quot.sound]`:

```
'ZetaGap.Paper1.exact_formula_Eprime' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.summableCoef_a1' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.summableCoef_a2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.norm_V_half_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.norm_V_three_halves_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.coefA_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.coefB_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.Emaj_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.abs_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.summable_Emaj' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.tsum_Emaj_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.norm_term_le_Emaj' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.summable_norm_Eprime_term' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.EC0_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.norm_inner_tsum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.log_X_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.Eprime_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.Eprime_a1_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.Eprime_a2_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.star_dirichletCharacter_eq_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.star_dirichletCharacter_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.stdAddChar_mul_inv_eq_e' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.lemB_of_not_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.lemB_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.lemB' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.lemC' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.theorem11_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Parenthesisation: `#print Eprime` and `#check` of `Eprime_le`, `Eprime_a1_le`, `Eprime_a2_le`, `lemB`, `lemC` with `set_option pp.parens true` and `pp.coercions true` (scratch file, scratchpad) show (1/q) · (Σ_k ((b(k)/k) · (Σ'_n …))), the division ↑n / (↑k · ↑q) in ℝ, and e((↑n · ↑kbar)/↑q), e((−↑n · ↑qbar)/↑k), e(↑n/(↑k · ↑q)) as in the paper.

Trust boundary unchanged: `theorem11_of_moments : MomentsInput → Theorem11`.

Files outside the two new files: only the umbrella `ZetaGap/Paper1.lean` (git diff --stat: 10 insertions, 2 deletions). The S5 files and all committed files are untouched. Scratch files are in the session scratchpad, not in the tree.

## Deviations

1. Lemma lem:B is stated with χ̄ as `star χ` (pointwise conjugation), not M1's χ⁻¹; the bridge is `star_dirichletCharacter_eq_inv`. The committed Section 4 files (S4Exact, S4ExactSum) use χ⁻¹; consumers can use either.
2. Lemma lem:C carries k k̄ ≡ 1 (mod q) as an explicit hypothesis (the paper's k̄ is the one of Lemma lem:B).
3. Proposition prop:Eprime is proved with an explicit constant EC · B_P · B_ν (B₁ = 1, B₂ = B_P) instead of ≪_P, and for a general coefficient with ‖a(n)‖ ≤ B τ₃(n) log³ n. The hypothesis 3 ≤ q is explicit (the paper's standing q ≥ 3); it is what makes X = kq(1+T) ≥ 3, the range of Lemma lem:coef.
4. The n ≤ X terms carry no factor e^{1/σ²}; the paper's final bound absorbs them through e^{1/σ²} ≥ 1 without saying so (line 843-844). Lean does the same, explicitly. This is a remark, not an error in the paper.

## Paper findings

None. Lines 833-845 were checked step by step: (eq:Vbounds) at r = n/kq gives T(kq)^{1/2}X^{1/2}(log X)^5 = T(1+T)^{1/2}kq(log X)^5 for n ≤ X and e^{1/σ²}T(1+T)(kq)^{3/2}X^{−1/2}(log X)^5 = e^{1/σ²}T(1+T)^{1/2}kq(log X)^5 for n > X, as the paper says; the factor 2|b(k)|/(kq) is the 1/q · b(k)/k of E' times the two kernels V_±; log X ≤ 4L holds for k < q, T ≤ q, q ≥ 2 (X ≤ 2q³ ≤ q⁴). Lemma lem:C does not say what n is and relies on the k̄ of Lemma lem:B (deviation 2); this is presentation, not an error.

## What M6b needs next

* **The identification I(χ) = I_ν(χ) for a = a_ν** (line 805: "With a = a_ν in Proposition prop:exact, I = I_ν"): `Iexact θ P q χ σ T a` (S4Exact) must be matched with Section 2's `I1`, `I2` (ContourStatement.lean, lines 50 and 55), i.e. on Re s = 3/2 the Dirichlet series Σ a_ν(n)χ(n)n^{−s} must be identified with the L-function factor of the integrand (for ν = 1, (L'/L)(s,χ)·L'(s,χ) in `I1`; for ν = 2, the factor inside `G2`). `summableCoef_a1`, `summableCoef_a2` give the hypothesis of `exact_formula` for a = a_ν; the identification of the series is not done. Also the permutation χ ↦ χ̄ of the non-principal characters for Σ_χ I₁(χ̄) = Σ_χ I₁(χ) (lines 805-806).
* **(eq:split) and (eq:Main)** (lines 807-815): Main_ν with μ(K_n)/φ(K_n), K_n = k/(n,k), and E_ν := the rest of the first line. This needs Lemma lem:delta (line 849 ff.), the first item of M6b.
* Then, per the M4d plan: the mollifier sums thm:mollsum, Proposition prop:Anu, Proposition prop:nonprincipal (the first consumer of `W_eq_lineInt` and `What_bound`).
* The hostile statement review of the six files of `PAPER1-M6a.md` and of the two files of this record is pending.

## After the statement reviews (17 December 2026)

The two hostile statement reviews of group A (`PAPER1-A-HOSTILE-OPUS.md`, 12 December 2026; `PAPER1-A-HOSTILE-FABLE.md`, 16 December 2026; compared in `REVIEW-COMPARISON-OPUS-FABLE.md`) found no FAIL. Changes made to this record (documentation only; no Lean statement changed):

* The `Admissible` caveat (both reviews): Lean's c₂ = 600 makes `Admissible` stronger than the paper's admissibility, so `Eprime_le` and the theorems assuming `Admissible` are weaker than the paper on σ ∈ (1/2400, about 1/117]. The sentence "No statement is weaker than the paper's" below the statement table now says so. The same caveat was added to the docstrings of `Eprime_le` and the header of S4Eprime.lean.
* The coefficient hypothesis of `Eprime_le` forces a(0) = a(1) = 0 (Opus); noted in the table row and in the docstring.
* Line numbers (Opus): "With a = a_ν in Proposition prop:exact, I = I_ν" is TeX line 805 (was cited as 806), and "χ ↦ χ̄ permutes the non-principal characters" is lines 805-806 (was 806-807 and 807). Corrected here and in S4Eprime.lean and S4Split.lean.
