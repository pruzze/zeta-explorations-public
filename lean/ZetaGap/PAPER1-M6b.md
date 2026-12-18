Status: 2026-12-12 08:18 CET, by Claude (Opus subagent, the M6b prover) for the coordinator. Not committed (the coordinator commits); not yet reviewed by anyone. No statement or definition of a committed file was changed. The new statements are candidates until a separate hostile statement review. (Update 17 December 2026: committed in 977e305; reviewed in the statement reviews of group A, no FAIL; see the last section.)

# Paper 1 in Lean 4, milestone M6b (partial): I = I_ν, (eq:split), Lemma lem:delta, (eq:decomp)

Paper: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition); line numbers refer to it and were checked with awk for this record. Previous records: `PAPER1-M4d.md` (its plan defines M6b), `PAPER1-M6a.md`, `PAPER1-M6a-completion.md` (its "What M6b needs next" list).

Scope given by the coordinator, in order: (1) I(χ) = I_ν(χ) for a = a_ν and Σ_χ I₁(χ̄) = Σ_χ I₁(χ); (2) Lemma lem:delta, (eq:split), (eq:Main); (3) Theorem thm:mollsum, Proposition prop:Anu, Proposition prop:nonprincipal. Items (1) and (2) are done, with (eq:decomp) and the reduction of E_ν to it in addition. Of item (3) only the first step of the proof of Proposition prop:nonprincipal (its Mellin representation on Re s = 3/2) is done; thm:mollsum, prop:Anu and the rest of prop:nonprincipal are left for M6c.

## Files

| File | Lines | Theorems | Content |
| --- | --- | --- | --- |
| `ZetaGap/Paper1/S4Split.lean` (new) | 357 | 24 (+ defs `cplxAF`, `Kn`, `muPhi`, `MainNu`, `Enu`, `firstLine`) | Σ a₁χn^{−s} = (L'/L)L', Σ a₂χn^{−s} = (L'/L)L'²M on Re s > 1; `Iexact` at a₁, a₂ is `I1`, `I2`; χ ↦ χ̄ on the non-principal characters; Main_ν, E_ν; (eq:split) |
| `ZetaGap/Paper1/S4GaussInduced.lean` (new) | 335 | 15 (+ def `primSum`) | Ramanujan's sum c_M(1) = μ(M); the Gauss sum of an induced character, coprime case; Σ_χ χ(a)τ(χ̄) = φ(N)e(a/N); the characters modulo N reindexed by conductor and primitive inducing character |
| `ZetaGap/Paper1/S4Delta.lean` (new) | 381 | 8 (+ defs `deltaKD`, `pwTerm`, `expTerm`) | Lemma lem:delta: (eq:pointwise) proved from S4GaussInduced, (eq:delta) with equality for d ∣ k/K, τ(ψ̄) in the paper's form |
| `ZetaGap/Paper1/S4Decomp.lean` (new) | 238 | 6 (+ defs `decompTerm`, `decompH`) | (eq:decomp); E_ν as the sum over k and both signs of b(k)(q−1)/(qk) times its right side |
| `ZetaGap/Paper1/S4ColumnMellin.lean` (new) | 301 | 7 (+ def `Apsi`) | the first display of the proof of Proposition prop:nonprincipal: the N-column as a line integral on Re s = 3/2 (first consumer of `W_eq_lineInt`) |
| `ZetaGap/Paper1.lean` (umbrella) | +16 | – | five import lines and an M6b header paragraph |

Total 1,612 new lines, 60 theorems.

## Statement table

| Paper (lines) | Lean name | Relation to the paper |
| --- | --- | --- |
| A₁ = (L'/L)L' (381-382) | `Aser_a1_eq` | **exact**: for every χ modulo q (q ≥ 1) and Re s > 1, Σ_n a₁(n)χ(n)n^{−s} (`Aser` of S4Exact, a₁ = Λ*log of S4Coef cast to ℂ) = logDeriv L(·,χ)(s) · L'(s,χ). From Mathlib's `LSeries_convolution'`, `LSeries_twist_vonMangoldt_eq`, `LSeries_deriv`, `mul_convolution_distrib` |
| A₂ = (L'/L)L'²M (381-382) | `Aser_a2_eq` | **exact**: same for a₂ = −Λ*log*log*b, = logDeriv L · L'² · M(s,χ) |
| "With a = a_ν in Proposition prop:exact, I = I_ν" (805) | `Iexact_a1_eq_I1`, `Iexact_a2_eq_I2` | **exact**: `Iexact θ P q χ σ T a₁ = I1 θ P q χ σ T` and the same for a₂, `I2` (ContourStatement.lean), for all θ, P, χ, σ, T (pointwise equality of the integrands on Re s = 3/2) |
| "χ ↦ χ̄ permutes the non-principal characters, Σ_χ I₁(χ̄) = Σ_χ I₁(χ)" (805-806) | `sum_nonprincipal_inv`, `sum_I1_inv` | exact (general f; χ̄ = χ⁻¹) |
| K_n := k/(n,k), μ(K_n)/φ(K_n) (812-814) | `Kn`, `muPhi`, `norm_muPhi_le` | definitions; ‖μ(K_n)/φ(K_n)‖ ≤ 1 for k ≥ 1 (no division by 0: K_n ≥ 1, `Kn_pos`) |
| Main_ν (eq:Main, 811-815) | `MainNu θ P q σ T a` | the paper's, for a general coefficient a; W = W_+ + W_− is M4b's `Wsum` |
| E_ν, "the rest of the first line" (816) | `Enu θ P q σ T a qb`, `Enu_eq_rest` | defined as the first line with μ(K_n)/φ(K_n) subtracted inside the n-sum (the form used in (eq:decomp), line 920-922); `Enu_eq_rest`: first line = Main_ν + E_ν, so `Enu` is the paper's E_ν. Hypotheses: q prime, 0 < σ ≤ 1, T > 0, Σ|a(n)|n^{−3/2} < ∞ |
| (eq:split) (807-810) | `split_general`, `split_one`, `split_two` | **exact**: under the hypotheses of Proposition prop:exact (q prime, 0 < σ ≤ 1, T > 0, y < q, q q̄ ≡ 1 (mod k) for k ≤ y), Σ_{χ≠χ₀} I(χ) = Main + E + E'; for ν = 1 in the form Σ_χ I₁(χ̄) = Σ_χ I₁(χ) = Main₁ + E₁ + E'₁ (the term of Proposition 2.4), for ν = 2, Σ_χ I₂(χ) = Main₂ + E₂ + E'₂. E' is M6a's `Eprime` |
| Lemma lem:delta, definition of δ (853-856) | `deltaKD K k d ψ` | the paper's: ψ(−1) μ(k/dK) ψ̄(k/dK) d/φ(k) if d ∣ k/K, else 0; ψ̄ = ψ⁻¹ |
| τ(ψ̄) := Σ_{a mod K} ψ̄(a)e(a/K) (852) | `gaussSum ψ⁻¹ ZMod.stdAddChar`, `gaussSum_inv_eq_sum_e` | bridge: equal to Σ_{a<K} ψ⁻¹(a) e(a/K) with M1's `e` |
| (eq:pointwise) (858-865) | `lemDelta_pointwise` (sign ε = ±1), `lemDelta_pointwise_plus`, `lemDelta_pointwise_minus` | **stronger than the paper**: k ≥ 1 squarefree, q any integer `qq` with q q̄ ≡ 1 (mod k) (which implies (k,q) = 1), every n ≥ 0 (the paper: n ≥ 1): e(−ε n q̄/k) − μ(K_n)/φ(K_n) = Σ_{K∣k, K>1} `pwTerm k qq ε n K`, where `pwTerm` is Σ over ψ modulo K with conductor K (= primitive) of τ(ψ̄) ψ̄(εq) Σ_{d∣(n,k)} δ(K,k,d,ψ) ψ(n/d). The two corollaries are the two signs in the syntactic form of `Enu` |
| (eq:delta) (866-868) | `norm_deltaKD_le` | exact (stronger: no hypothesis on k, d, ψ) |
| "it holds with equality for d ∣ k/K" (904-905) | `norm_deltaKD_eq` | exact, for k squarefree, K ∣ k |
| (eq:decomp) (908-919) | `decomp` | **exact**, for a general coefficient a with Σ|a(n)|n^{−3/2} < ∞ (a_ν: M6a's `summableCoef_a1/2`): k ≥ 1 squarefree, (k,q) = 1, q prime, q q̄ ≡ 1 (mod k), 0 < σ ≤ 1, T > 0, ε = ±1: Σ_{(n,q)=1} a(n)[e(−εnq̄/k) − μ(K_n)/φ(K_n)]W_ε(n/kq) = Σ_{K∣k,K>1} `decompTerm σ T q a k ε K` (Σ*_ψ τ(ψ̄) ψ̄(εq) Σ_{d∣k} δ Σ_{(N,q)=1} a(dN)ψ(N)W_ε(dN/kq)) |
| "So E_ν is the sum over k ≤ y and both signs of b(k)(q−1)/(qk) times the right side of (eq:decomp)" (920-922) | `Enu_eq_decomp` | exact; terms with k not squarefree are written as 0 (b(k) = 0 there, proved inside) |
| A_ν(s,ψ,d) := Σ_{m≥1} a_ν(md)ψ(m)m^{−s} (995) | `Apsi a ψ d s` | definition for a general a, with a(dm) for a(md) and the m = 0 term excluded explicitly |
| splitting N according to q ∣ N (1048) | `coprime_part_eq` | Σ_{(N,q)=1} a(dN)ψ(N)N^{−s} = A(s,ψ,d) − ψ(q)q^{−s}A(s,ψ,dq) on Re s = 3/2, q prime |
| the first display of the proof of prop:nonprincipal (1047-1054) | `column_eq_lineInt`, `integrable_column_integrand` | **exact and more general**: for q prime, k, d ≥ 1, any character ψ modulo any K (no primitivity, squarefreeness, d ∣ k needed), ε = ±1, σ admissible for T (the section's standing assumption, line 749; needed by M4d's `W_eq_lineInt`; Lean's `Admissible` has c₂ = 600 and is stronger than the paper's, see below the table), Σ|a(n)|n^{−3/2} < ∞: Σ_{(N,q)=1} a(dN)ψ(N)W_ε(dN/kq) = (2πi)^{−1}∫_{(3/2)} Ŵ_ε(s)(kq/d)^s[A(s,ψ,d) − ψ(q)q^{−s}A(s,ψ,dq)] ds, with the integrand integrable |

Helper results (same files, all proved, not paper statements): `ramanujan_one` (Σ_{y∈(ℤ/M)ˣ} e(y/M) = μ(M)), `gaussSum_changeLevel`, `gaussSum_changeLevel'` (τ(χ) = μ(N/K)ψ(N/K)τ(ψ) for χ modulo N induced by ψ modulo K, (K, N/K) = 1), `sum_char_mul_gaussSum_inv` (Σ_χ χ(a)τ(χ̄) = φ(N)e(a/N), a a unit), `sum_by_conductor`, `dsum_eq` (the d-sum of (eq:pointwise)), `sum_moebius_div_mul` (Σ_{d∣g} μ(g/d)d = φ(g)), `summable_column`, `summable_column_one`, `summable_decompH`, `summable_sub`, `summable_Apsi_term`, and the CRT and character-value bridges `cr_fst`, `cr_snd`, `stdAddChar_split`, `changeLevel_cr`, `inv_apply_unit`, `inv_mul_self_unit`, `inv_apply_of_mul_eq_one`.

Nothing is weaker than the paper except through `Admissible` (corrected 17 December 2026; the sentence read "Nothing is weaker than the paper."): Lean's `Admissible` (WeightTail.lean:300-303) uses c₂ = 600, larger than the paper's c₂ (about 29.3), so `column_eq_lineInt` and `integrable_column_integrand` are weaker than the paper on σ ∈ (1/2400, about 1/117]; the standing σ = ωL^{−1/2} is admissible in Lean's sense for large q (`eventually_admissible_M7`). No input is carried as a hypothesis: Lemma lem:delta, whose proof in the paper cites [CGG, (5.6)-(5.13)], is proved from scratch (next section), so no literature result enters.

Junk values. Every `tsum` in a new statement has its summability proved: the n-columns of `MainNu`, `Enu`, `firstLine` (`summable_column`, used in `Enu_eq_rest`), the N-columns in `decompTerm` (`summable_decompH` and the injective reindexing in `decomp`), `Apsi` on Re s = 3/2 (`summable_Apsi_term`); the Dirichlet series in `Aser_a1_eq`, `Aser_a2_eq` are Mathlib L-series with `LSeriesSummable` proved on Re s > 1. The `lineInt` of `column_eq_lineInt` has an integrable integrand (`integrable_column_integrand`), and the proof itself goes through `integral_tsum_of_summable_integral_norm`. Divisions: by φ(k), φ(K_n), φ(k') ≥ 1 for k ≥ 1; by k, q, d ≥ 1; k/(dK), k/(n,k), n/d are natural-number divisions used only where they are exact (d ∣ k/K, (n,k) ∣ k, d ∣ n), and `deltaKD` is 0 off d ∣ k/K exactly as in the paper. `logDeriv` appears only on Re s = 3/2 > 1, where L(s,χ) ≠ 0 (Mathlib's `LSeries_ne_zero_of_one_lt_re` is used inside `LSeries_twist_vonMangoldt_eq`). cpow: n^{−s} with n ≥ 1 (n = 0 excluded or killed by 0^{−s} = 0 for Re s = 3/2), (kq/d)^s with kq/d > 0. The dependent sums over K use `if h : K ≠ 0 then haveI : NeZero K := ⟨h⟩; ... else 0`; K = 0 never occurs in the sums (K ∈ divisors of k ≥ 1).

## Lemma lem:delta without the citation

The paper's proof (lines 873-906) takes the decomposition of e(−m/k) over primitive characters from [CGG, (5.6)-(5.11)] and its coefficients from [CGG, (5.12)], then specialises to squarefree k. The Lean proof does not use CGG; it goes the direct way (S4Delta.lean header):

1. g = (n,k), k = g k', n = g m with (m,k') = 1 and (g,k') = 1 (k squarefree); e(∓n q̄/k) = e(a/k') with a = ∓m q̄ a unit modulo k'.
2. φ(k') e(a/k') = Σ_{χ mod k'} χ(a) τ(χ̄) (orthogonality).
3. Group the χ by their primitive inducing character ψ of conductor K ∣ k' (`sum_by_conductor`); for k' squarefree, τ(χ̄) = μ(k'/K) ψ̄(k'/K) τ(ψ̄) (`gaussSum_changeLevel'`, via the Chinese remainder theorem and c_M(1) = μ(M)). The term K = 1 is μ(k') and μ(k')/φ(k') = μ(K_n)/φ(K_n).
4. The paper's right side reduces to the same thing: Σ_{d∣g} δ(K,k,d,ψ) ψ(n/d) = [K ∣ k'] ψ(−1)μ(k'/K)ψ̄(k'/K)ψ(m)/φ(k') (`dsum_eq`; this is the computation of lines 891-903 in the other direction), and ψ̄(εq)ψ(−1)ψ(m) = ψ(−ε m q̄).

## Verification

Build (`lake build` in `lean/ZetaGap`, PATH with `~/.elan/bin`, toolchain and Mathlib pin unchanged):

```
Build completed successfully (8884 jobs).
```

The five new files build without errors; the remaining warnings are style lints (100-character lines in S4GaussInduced, S4Decomp, S4ColumnMellin; two `show` lints in S4GaussInduced), as in the other Paper1 files. The `error:` text in the build log comes from a pre-existing docstring lint warning in `ZetaGap/Upstream/Analytic/Stirling.lean:61`, not from this milestone.

Greps (`grep -nE "sorry|admit|native_decide|^axiom"` over the five new files and `ZetaGap/Paper1.lean`): no output, exit status 1.

Axioms: a scratch file in the session scratchpad (outside the source tree) importing `ZetaGap.Paper1`, with `#print axioms` for every theorem of the five new files (60, names by `grep -oE "^theorem [^ ]+"`) and for `theorem11_of_moments`, run with `lake env lean`: 61 lines; 60 (59 new theorems and `theorem11_of_moments`) print `[propext, Classical.choice, Quot.sound]`, and `Kn_pos` prints a subset:

```
'ZetaGap.Paper1.Kn_pos' depends on axioms: [propext, Quot.sound]
'ZetaGap.Paper1.Aser_a1_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.Aser_a2_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.Iexact_a1_eq_I1' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.Iexact_a2_eq_I2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.sum_I1_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.Enu_eq_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.split_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.split_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.split_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.ramanujan_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.gaussSum_changeLevel' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.sum_char_mul_gaussSum_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.sum_by_conductor' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.dsum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.lemDelta_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.norm_deltaKD_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.norm_deltaKD_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.Enu_eq_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.coprime_part_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.column_eq_lineInt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.integrable_column_integrand' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.theorem11_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(the excerpt shows the main names; the full 61-line output is in the scratchpad, `ax_out.txt`).

Parenthesisation: `#print` of `MainNu`, `Enu`, `deltaKD`, `pwTerm`, `decompTerm`, `Apsi` and `#check` of `lemDelta_pointwise`, `column_eq_lineInt`, `split_one` with `set_option pp.parens true` and `pp.coercions true` (scratch file): ((q−1)/q) · (Σ_k ((b(k)/k) · (Σ'_n ...))), the n-sums inside the k-sums, e((−(n · q̄))/k), real division n/(k q), δ = ((((ψ(−1) · μ) · ψ̄(·)) · d)/φ(k)), the N-sum inside the d-sum inside the ψ-sum, and (W_ε applied to ((d N)/(k q))), as in the paper.

Trust boundary unchanged: `theorem11_of_moments : MomentsInput → Theorem11`.

Files outside the five new files: only the umbrella `ZetaGap/Paper1.lean` (`git diff --stat`: 16 insertions). No committed file and no S5 file was touched. Scratch files are in the session scratchpad, not in the tree.

## Deviations

1. ψ̄ is `ψ⁻¹` (as in S4Exact/S4ExactSum; S4BC's `star_dirichletCharacter_eq_inv` bridges to conjugation). "Primitive modulo K" is the decidable filter `ψ.conductor = K`, definitionally Mathlib's `IsPrimitive`.
2. The sign ± is ε ∈ {1, −1} (ε = 1 the upper sign); W_+ = `W σ T 1`, W_− = `W σ T (-1)` as in M4b.
3. E_ν is defined in its (eq:decomp) form and proved equal to "the rest of the first line" (`Enu_eq_rest`); Main_ν is `MainNu` (renamed from `Main` to avoid a clash with Section 5 names).
4. `lemDelta_pointwise` is stronger than the paper (any integer q with an inverse modulo k; n ≥ 0).
5. `Apsi` uses a(dm) for the paper's a(md) and excludes m = 0 explicitly.
6. `column_eq_lineInt` assumes σ admissible for T (the section's standing assumption, line 749; Lean's `Admissible` with c₂ = 600, stronger than the paper's), because M4d's `W_eq_lineInt` does; it does not assume ψ primitive, k squarefree or d ∣ k.
7. `Kn_pos` depends on the axioms [propext, Quot.sound] only (a subset of the standard three).

## Paper findings

None. Checked: lines 805-816 (I = I_ν holds for every χ, without hypothesis, by the identity of Dirichlet series on Re s = 3/2 > 1); lines 849-906 (with the direct proof above, the sign conventions ψ̄(±q) and e(∓n q̄/k) agree; the K = 1 term Σ_{d∣g} μ(k/d)d/φ(k) = μ(k/g)φ(g)/φ(k) of line 902 is correct for squarefree k; the equality case of (eq:delta) needs k squarefree, which the lemma assumes); lines 908-922 ((k,q) = 1 follows from k ≤ y < q; (n,q) = 1 ↔ (N,q) = 1 for n = dN, d ∣ k); lines 1047-1054 (the splitting N = qM gives ψ(q)q^{−s}A(s,ψ,dq) as written). Presentation remarks, not errors: Lemma lem:delta's hypothesis (k,q) = 1 is implied by q q̄ ≡ 1 (mod k); (eq:pointwise) also holds for n = 0.

## What is left for M6c

* **Theorem thm:mollsum** (lines 959-990): the Perron-type integral (2πi)^{−1}∫_{(1)} x^w w^{−j−1} dw = 1_{x≥1}(log x)^j/j!, G_h = 1/(LΦ) on Re u > 1, the shift to Re w = −ε with the residue at w = 0 and Cauchy's estimates. Its hypothesis (1/L holomorphic on Re u > 1/2 with the stated bound) is part of the statement.
* **Lemma lem:lindelof** (lines 932-957): proved in the paper by citing Titchmarsh §14.2; per the rules it must be carried as an explicit hypothesis (a structure field), not asserted.
* **Proposition prop:Anu** (lines 992-1034): (eq:shift) (an elementary bijection, a good first target), the factorisation of A_ν into F₁, F₂ and B, holomorphy on Re s > 1/2 and the bound (needs lem:lindelof and thm:mollsum).
* **Proposition prop:nonprincipal** (lines 1036-1070): after `column_eq_lineInt`, the line shift from 3/2 to 1/2 + 2ε (holomorphy of the bracket from prop:Anu; horizontal segments → 0 by `What_bound`'s (1+|t|)^{−2} against the bound of prop:Anu), then the assembly over d, ψ, K, k with |τ(ψ̄)| = K^{1/2} for primitive ψ (whether Mathlib has this for composite K was not checked), `norm_deltaKD_le` and `Enu_eq_decomp`.
* The M6c items of the M4d plan (lem:Dnu, prop:reduction, prop:euler, lem:scaling, prop:Q, thm:principal). Lemma lem:zetaRH is to come from the section-neutral `ZetaRH.lean` of the M5b prover (coordinator note); M6b did not need it.
* The hostile statement review of the five files of this record.

## After the statement reviews (17 December 2026)

The two hostile statement reviews of group A (`PAPER1-A-HOSTILE-OPUS.md`, 12 December 2026; `PAPER1-A-HOSTILE-FABLE.md`, 16 December 2026; compared in `REVIEW-COMPARISON-OPUS-FABLE.md`) found no FAIL. Changes (documentation only; no Lean statement changed):

* The `Admissible` caveat (both reviews): c₂ = 600 makes Lean's admissibility stronger than the paper's, so the theorems assuming it are weaker than the paper on σ ∈ (1/2400, about 1/117]. Added to the statement-table row of `column_eq_lineInt`, the sentence below the table and Deviation 6, and to the docstring of `column_eq_lineInt`.
* `Apsi` (both reviews) is a `tsum`: it is the paper's A(s,ψ,d) where the series converges (Re s > 1 for a = a_ν, in particular on Re s = 3/2 where it is used), not the continuation of Proposition prop:Anu, which is `A1cont`/`A2cont` (S4AnuDefs.lean). Said in the docstring of `Apsi` (S4ColumnMellin.lean).
* Optional docstring notes applied: `deltaKD` is the paper's δ (lem:delta) for K ∣ k (S4Delta.lean); `tsum_tail_le` points to the summability theorem it is used with.
