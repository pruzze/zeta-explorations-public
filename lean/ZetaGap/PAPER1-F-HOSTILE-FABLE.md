# Hostile statement review, group F: milestone M7 (PAPER1-M7.md)

Status: 2026-12-16 23:45 CET, Fable 5.1 (hostile statement reviewer), sealed. Worktree
`scratchpad/fable/wt-review-f` at commit ce388d2 ("WORKLOG: M7, Theorem 1.1 from ZetaRHBounds
and LindelofBounds"), read-only. Read: `lean/ZetaGap/PAPER1-M7.md` (the record, 164 lines);
the seven M7 files `M7R1Defs.lean`, `M7R1Series.lean` (statements), `M7R1Shift.lean`
(statements), `M7R1Weight.lean`, `M7R1.lean` (statement regions), `M7Asymp.lean`,
`M7Moments.lean` (whole), and the coordinator's `M7Final.lean` (present in the tree and
imported by the umbrella `Paper1.lean`, lines 232-242 and 438, but not described in the
record); the inherited definitions and inputs they rest on (`Defs.lean` 55-180,
`ContourDefs.lean` `ell`, `ContourStatement.lean` `lineInt`/`R1`, `WeightTail.lean`
`Admissible`, `WeightBounds.lean` `cTwo`, `ExplicitFormula.lean` `kappa`/`ellHalf`,
`S4Coef.lean` `a1`/`bArith`/`Pbound`, `S4Exact.lean` `Aser`/`SummableCoef`, `GRHBridge.lean`,
`Statement.lean` `Theorem11`, `MomentsInput.lean`, `ZetaRH.lean`, `S4Lindelof.lean`,
`S4Principal.lean` `ScalingConclusion`/`thmPrincipal`, `S4ScalingFinal.lean`
`scalingConclusion_holds`, `S5Cont.lean` `thm_cont`, `S4Nonprincipal.lean` `propNonprincipal`,
`S4Eprime.lean` `Eprime_a1_le`, `KernelKcal.lean` `Kcal_le_q_rpow'`); the paper
`after-grh/paper1-arxiv/cgg-family-arxiv.tex` at lines 67-82 (Theorem 1.1), 180-242
(notation, Definition 2.2), 251-280 (Lemma 2.3), 346-380 (standing assumptions, S_1, S_2,
R_1), 395-401 (Proposition 2.4), 807-835 ((eq:split), Proposition prop:Eprime), 932-953
(Lemma lem:lindelof), 1036-1044 (prop:nonprincipal), 1082-1098 (Lemma lem:zetaRH), 1421-1432
(thm:principal), 1492-1529 (lem:stirling, lem:orth), 1816-1829 (thm:cont), 2026-2113 (Section
7: lem:R1 and Theorem 7.2 with proofs). Run (scratch under `review-scratch-F/`, outside the
tree): `axF.lean` (`#print axioms` on the 20 main theorems, `pp.parens` `#check` of the main
statements, `#print` of the eight definitions and of `ArithmeticFunction.log`, `Admissible`,
`cTwo`, two consumer `example`s), exit 0; `axAllF.lean` (`#print axioms` on all 76 public
theorems of the eight M7 files), exit 0, 76/76 `[propext, Classical.choice, Quot.sound]`;
`grep -nE "sorry|admit|native_decide|^axiom"` over the M7 files and `Paper1.lean`: no output.
Build not re-run (the worktree's `.lake` was already built; `lake env lean` on the scratch
files found every M7 olean). Not read: any file whose name contains HOSTILE; any other
review.

## Verdicts

| # | Item | Verdict |
| --- | --- | --- |
| 1 | `moments_M7` (Theorem 7.2, lines 2070-2086) against `MomentsInput.moments` and the paper | HOLDS |
| 2 | `momentsInput_of_bounds`, `theorem11_of_bounds` (the trust boundary) | HOLDS |
| 3 | `theorem11_of_RHbounds`, `momentsInput_of_RHbounds` (M7Final.lean, Theorem 1.1 from the two structures) | HOLDS WITH MINOR POINTS (not in the record) |
| 4 | `lemR1_M7` (Lemma lem:R1, lines 2028-2034) | HOLDS WITH MINOR POINTS (declared weakening, Deviation 1; sufficient for its only consumer) |
| 5 | `beta0M7`, `beta1M7`, `beta2M7` (lines 2039-2041) | HOLDS WITH MINOR POINTS (line reference) |
| 6 | `LFunction_mul_M_eq_M7`, `deriv_LFunction_mul_M_eq_M7`, `logDeriv_mul_deriv_mul_M_eq_M7` (lines 2040-2042) | HOLDS |
| 7 | `abs_beta0M7_le`, `abs_beta1M7_le`, `abs_beta2M7_le` (line 2043) | HOLDS |
| 8 | `paritySumM7`, `norm_paritySumM7_le`, `paritySumM7_one` (Lemma lem:orth at b = 1, lines 1522-1529, 2044-2045) | HOLDS |
| 9 | `cM7`, `EchiM7`, `bcoef_one_M7`, `G1_eq_M7` (lines 2037-2042) | HOLDS |
| 10 | `integrable_ell_sq_wtilde_M7`, `lineInt_ell_sq_wtilde_M7` (lines 2059-2061) | HOLDS WITH MINOR POINTS (unused hypotheses) |
| 11 | `tailM7`, `abs_ellHalf_sq_sub_le_M7`, `abs_integral_ellHalf_sq_sub_M7`, `abs_J_sub_M7`, `abs_J_le_M7`, `norm_wtilde_three_half_le_M7` (lines 2045-2046, 2062-2067) | HOLDS |
| 12 | `exp_div_sigma_sq_M7`, `exp_inv_sigma_sq_le_M7` (line 2105, 349-353) | HOLDS WITH MINOR POINTS (line reference) |
| 13 | `eventually_seven_div_omega_sq_le_M7`, `eventually_log_le_M7`, `eventually_pow_le_M7`, `eventually_admissible_M7` (lines 2111-2112, 352-355) | HOLDS |
| 14 | The hypothesis structures `ZetaRHBounds`, `LindelofBounds` (truth, non-vacuity, uniformity in the modulus) | HOLDS |
| 15 | The record's Deviations 1-6 | HOLDS |
| 16 | The record's "Paper findings", line references and counts | HOLDS WITH MINOR POINTS |
| 17 | Axioms of the main theorems | HOLDS |

No FAIL. No rule violation found. The minor points are documentation only and are listed
under "Documentation points".

## 1. `moments_M7` (M7Moments.lean 433-448)

The statement is byte-for-byte the type of the field `moments` of `MomentsInput`
(MomentsInput.lean 32-44); the anonymous constructor `⟨moments_M7 hZ hL hS⟩` in
`momentsInput_of_bounds` (M7Moments.lean 733) checks this in the kernel, and my scratch
`example ... : MomentsInput := { moments := moments_M7 hZ hL hS }` elaborates.

Against the paper (lines 2070-2086). Hypotheses: "L(s,ψ) ≠ 0 for Re s > 1/2 for every
primitive ψ of conductor K with 1 < K ≤ q^θ" is `∀ K [NeZero K], 1 < K → (K:ℝ) ≤ q^θ →
NonvanishingRightOfHalfPrimitive K` (GRHBridge.lean 39-41: every `IsPrimitive` ψ mod K,
L(ψ,s) ≠ 0 for Re s > 1/2); "the Riemann hypothesis" is `RiemannHypothesisStrip`; "standing
assumptions" are θ ∈ (0,1/2), `AdmissibleP P` (P(0) = 0, P(1) = 1, line 224), σ = `sigma q`
(ω L^{-1/2}, ω = max(3, log L), Defs.lean 69-72 = line 349), `InWindow A T₀ q T` (T₀ ≤ T ≤
(log q)^A). Conclusion: the paper's "S_ν(w) = (q−2)𝔪L^{ν+1}(c_ν + O(log(T+2)/L) + o(1))
uniformly in T" is rendered as ∀ ε > 0 ∃ Q₀ ∀ prime q ≥ Q₀ ∀ T in the window,
‖S_ν − (q−2)𝔪L^{ν+1}c_ν‖ ≤ ε(q−2)𝔪L^{ν+1}, with c₁ = 1/2 + θ∫P and c₂ = λ(θ,P) (`lam`,
Defs.lean 139-140, = line 2075-2076). In the window log(T+2)/L ≤ (A log L + log 3)/L → 0
uniformly, so the paper's O(log(T+2)/L) is part of a uniform o(1): the two forms are
equivalent on the paper's domain (Deviation 2 of the record is correct). Q₀ is chosen before
the GRH hypotheses and before T, so "uniformly in T" holds with the paper's dependence
(θ, P, A, T₀, ε).

The record's point 1 (accidental strength of an input). `thmPrincipal` (S4Principal.lean
238-251) has the order ∃C₁ ∃C₂(·) ∀A ∃q₀ ∀ε ∈ (0,1/16] ∀q ≥ q₀ ..., i.e. q₀ = q₀(θ,P,A)
independent of ε and C₂ = C₂(ε,θ,P): this is the paper's thm:principal (lines 1421-1432,
"q ≥ q₀(θ,P,A)", "O_{ε,P}"), so using it at ε = 1/16 after A is fixed is exactly what the
paper does (line 2109). `thm_cont` (S5Cont.lean 396-407) is the paper's thm:cont (lines
1816-1829) with δ = min(1/2−θ,1/4) − 3ε, used at ε = min(1/2−θ,1/4)/6 so that δ > 0.
`propNonprincipal` (S4Nonprincipal.lean 561-571) gives C𝒦y^{1+13ε}q^{1/2+7ε}, which is the
paper's 𝒦y^{1+ε}q^{1/2+ε} (line 1041) after ε → 13ε (weaker, not stronger). `Eprime_a1_le`
(S4Eprime.lean 448-451) is prop:Eprime's e^{1/σ²}y(1+T)^{3/2}L⁵ under T ≤ q, y < q (line
833-835), both checked in the proof (`hTq`, `hy`). `Kcal_le_q_rpow'` is thm:mellin's
𝒦 ≤ q^{7/ω²} (line 635). No input is used in a form stronger than the paper's statement.

The GRH hypothesis of the field is used only to build `hGRH` for `propNonprincipal`
(M7Moments.lean 543-545, through `isPrimitive_def`, conductor = K); `RiemannHypothesisStrip`
is bound to `_` at line 518 and never used; RH enters only through `ZetaRHBounds` (as the
record says).

`pp.parens`: the field's two norms and bounds parenthesise as (sum − ↑((q−2)·𝔪·L^k·c)) and
ε·((q−2)·𝔪·L^k) (checked on `lemR1_M7` and read off the source for the field; the field is
inherited and unchanged).

## 2. `momentsInput_of_bounds`, `theorem11_of_bounds` (M7Moments.lean 730-740)

`momentsInput_of_bounds hZ hL hS : MomentsInput` is the constructor applied to `moments_M7`;
`theorem11_of_bounds` composes with `theorem11_of_moments` (MomentsInput.lean 60-61). The
hypothesis `hS : ∀ θ P, 0 < θ → θ < 1/2 → AdmissibleP P → ScalingConclusion θ P` is the
conclusion of Lemma lem:scaling (S4Principal.lean 40-50) for the field's θ, P; it is used
in `moments_M7` only as `hS θ P hθ hθ2 hP` (line 454), i.e. at the θ, P of the field. It is
implied by M6f's `scalingConclusion_holds hZ hθ hP.1` (S4ScalingFinal.lean 40-41: 0 < θ,
P(0) = 0 suffice), as the record states (line 19).

## 3. `theorem11_of_RHbounds`, `momentsInput_of_RHbounds` (M7Final.lean 17-23)

Not described in PAPER1-M7.md (the record's "What is left", item 1, says the one-line
corollary was "not added here"); WORKLOG line 7268 records that the coordinator added the file
after merging M6f. The statements are `ZetaRHBounds → LindelofBounds → Theorem11` and
`ZetaRHBounds → LindelofBounds → MomentsInput`, proved by `theorem11_of_bounds hZ hL (fun _θ
_P hθ _ hP => scalingConclusion_holds hZ hθ hP.1)`. `Theorem11 := DirichletLZerosOnLine →
Theorem11Conclusion` (Statement.lean 63); my scratch `example (hZ) (hL) (hG :
DirichletLZerosOnLine) : Theorem11Conclusion := theorem11_of_RHbounds hZ hL hG` elaborates, so
the downstream consumer (the paper's Theorem 1.1 as formalised) can use it as stated.
`#print axioms` of both and of `scalingConclusion_holds`: standard. The relation to the paper
is therefore: GRH (as `DirichletLZerosOnLine`) plus the two literature inputs of Lemma
lem:zetaRH and Lemma lem:lindelof (Titchmarsh §14.2 for ζ and for L(s,ψ)) imply the conclusion
of Theorem 1.1. Minor point: the record should name this file and theorem (documentation).

## 4. `lemR1_M7` (M7R1.lean 575-585)

Statement (pp.parens output in `review-scratch-F/axF_out.txt`): for 0 < θ and P admissible,
∃ C ≥ 0, ∀ prime q ≥ 3, ∀ σ T with 0 < σ ≤ 1, 0 < T,

  ‖Σ_{χ ∈ nonprincipal q} R₁(χ) − ↑((q−1)·𝔪(w)·L²)‖
  ≤ ((q−1)·𝔪)·((2L + D₀)·D₀) + (C·(L+C)²)·(q·𝒯 + ((1+q^{3/4})·e^{1/σ²})·((T+2)²·𝔪 + 𝒯)),

D₀ = log(T+3) + 6, 𝒯 = `tailM7 σ T` = 32√π·tailC 14·(1+T)^{14}·σ·e^{−1/(2σ²)}. Here `R1 θ P q
χ σ T = lineInt (G1 ...) (3/2)` with `lineInt f c = (2π)⁻¹∫ f(c+it) dt` (ContourStatement.lean
28, 47), which is the paper's (2πi)⁻¹∫_{(3/2)} (ds = i dt), and `G1` is [ℓ²L + 2ℓL' +
(L'/L)L'](s,χ)M(s,χ)w̃(s) (visible in the proof of `G1_eq_M7`, M7R1.lean 244-250; paper lines
383-384). `mw σ T = (2π)⁻¹∫ wR` (Defs.lean 99 = line 237), `Lq q = log q`.

Against lines 2028-2034: Σ_{χ≠χ₀}R₁(χ) = (q−1)𝔪L²(1 + O(log(T+2)/L)) + O_P(e^{1/σ²}(1+T)³L²).

* The main term (q−1)𝔪L² is the paper's (the paper's n = 1 term has the coefficient Σ_κ
  (q−1)/2 after the −1_{κ=0} part is moved to the error, lines 2050-2058); checked against the
  character count (q−1)/2 − 1_{κ=0} per parity (item 8).
* The first error term: (q−1)𝔪(2L + D₀)D₀. When D₀ ≤ L (true in the window for large q) it is
  ≤ 3(q−1)𝔪L·D₀ ≤ C'(q−1)𝔪L·log(T+2) (log(T+3) + 6 ≤ c·log(T+2) for T > 0), i.e. the paper's
  relative error with an explicit constant. Outside D₀ ≤ L it is larger (D₀² term) but that is
  outside the paper's domain.
* The second error term is weaker than the paper's O_P(e^{1/σ²}(1+T)³L²) by the factors
  1 + q^{3/4} and by q𝒯, exactly as Deviation 1 declares. Verified where the weakening comes
  from: `tail_sum_le_M7` (M7R1Series.lean 279-285) bounds Σ_{n ≥ q−1} by (1+q^{3/4})·Σ τ(n)(1+log
  n)²n^{−5/4} instead of the paper's q·Σ_j(jq/2)^{−3/2+ε}; `abs_J_sub_M7` keeps the tail
  2(L+7)²𝒯 of the n = 1 integral per character, which times (q−1) gives q𝒯. Sufficiency for
  the consumer is kernel-checked: `moments_M7` absorbs the whole bound into (ε/20)(q−2)𝔪L²
  through `r1_term_le_M7`, `tail_small_M7`, `r1_pow_small_M7` (M7Moments.lean 134-185,
  300-377), using e^{1/σ²} ≤ q^{1/9}, so q^{3/4}e^{1/σ²} ≤ q^{31/36}, and 𝒯 ≤ C L^{14A}
  e^{−1/(2σ²)} (`tailM7_le_M7`). Since lem:R1 has no other consumer in the paper, the
  weakening is acceptable under the review's rule 6.
* Quantifiers: C depends on θ, P only (it is 8 + C_ℓ + 162 B_P S₅ with C_ℓ absolute, M7R1.lean
  589) — the paper's O_P. The only conditions are q ≥ 3 prime, 0 < σ ≤ 1, T > 0: strictly more
  than the paper's domain (standing assumptions); no θ < 1/2, no y < q, no admissibility, as the
  record says (point 3). The paper's lemma holds "under the standing assumptions, as q → ∞";
  the Lean lemma is a finite-q inequality valid for all these parameters.
* Junk values: the LHS is a finite sum of `lineInt`s of integrable functions
  (`integrable_G1_line`, M4a; `R1_eq_M7` re-proves integrability of each piece), `mw` is a
  genuine integral (wR integrable for σ > 0, T > 0), `tailM7 σ T > 0`, all rpow bases positive.
  The bound cannot hold by a junk value.

Minor point: the lemma as formalised is a different (weaker) lemma than the paper's, so a
reader of the Lean file alone must rely on the docstring (M7R1.lean 565-574, present and
accurate) for the relation; the record's statement table (line 82) says the same.

## 5. `beta0M7`, `beta1M7`, `beta2M7` (M7R1Defs.lean 21-30)

`beta0M7 = ↑ArithmeticFunction.zeta * bArith θ P q` (ζ cast ℕ → ℝ through `natCoe`: 1 for n
≥ 1, 0 at 0; the proof of `abs_beta0M7_le` unfolds it with `natCoe_apply, zeta_apply`), so
β₀ = 1*b (line 2040). `beta1M7 = −(ArithmeticFunction.log * bArith θ P q)` with
`ArithmeticFunction.log n = Real.log n` (`#print`, `log_apply`), so β₁ = −log*b (line 2040); the
sign is right because L'(s,χ) = −Σ χ(n) log n·n^{−s} and χ is completely multiplicative, so
L'M = −Σ (log*b)(n)χ(n)n^{−s}. `beta2M7 = a1 * bArith θ P q` with `a1 = vonMangoldt * log`
(S4Coef.lean 27 = line 379), so β₂ = Λ*log*b (line 2041); (L'/L)·L' = (−ΣΛχn^{−s})(−Σlog
χn^{−s}) = Σ(Λ*log)χn^{−s}, two minus signs, as the record's point 6 says. `bArith θ P q n =
bcoef θ P q n` = μ(n)P(log(y/n)/log y) for n ≤ y, 0 otherwise (Defs.lean 106-110 = lines
225-226), with b(0) = 0 from μ(0) = 0. All three are `ArithmeticFunction ℝ`, as the paper's
real coefficients. The identities of item 6 confirm they are the coefficients of LM, L'M,
(L'/L)L'M.

Minor point: the docstring of `beta2M7` says "line 2040" and the record (lines 83, 163) says
"2039-2040"; β₂ := Λ*log*b is on line 2041 (`grep -n`).

## 6. The three Dirichlet-series identities (M7R1Series.lean 30-61)

`LFunction χ s * M θ P q χ s = Aser (↑∘beta0M7) χ s`, `deriv (LFunction χ) s * M = Aser
(↑∘beta1M7) χ s`, `logDeriv (LFunction χ) s * deriv (LFunction χ) s * M = Aser (↑∘beta2M7) χ s`,
each for 1 < Re s and every χ mod q (q ≥ 1 through `[NeZero q]`), with `Aser a χ s = Σ' a(n)
χ(n) n^{−s}` (S4Exact.lean 42-43). Paper lines 2040-2042. On Re s > 1 all series converge
absolutely (the proofs use `LSeries_convolution'` with the summability of each factor), so
the `tsum`s are genuine; `logDeriv` is evaluated where L(s,χ) ≠ 0 (Re s > 1, Euler product), so
`deriv L / L` is the genuine L'/L and not a junk 0. For the principal character `LFunction 1 s`
is Mathlib's L-function of the principal character (ζ with the Euler factors at p ∣ q removed),
still given by its Dirichlet series on Re s > 1, so the "every χ" of the record is right.
`cplxAF` is the coercion n ↦ ↑(f n) (S4Split.lean 44).

## 7. The coefficient bounds (M7R1Series.lean 91-128)

|β_j(n)| ≤ B_P·τ(n)·(1 + log n)² for every n and j = 0, 1, 2, with `Pbound P = Σ|coeff_i P|`
(S4Coef.lean 44-45) a bound for |P| on [0,1]. The paper (line 2043) states |c_κ(n;s)| ≪_P
τ₃(n)log²n log²(q(|t|+2)); the Lean bound on the β_j alone is of the shape τ(n)(1+log n)² ≤
τ₃(n)(1+log n)², sharper in the divisor function and with (1+log n)² in place of log²n (needed
at n = 1, where log n = 0 but β₀(1) = b(1) = 1). The ℓ-factors are bounded separately
(`norm_ell_three_half_le_M7`, item 11). Consistent with the paper's intent; nothing is claimed
that the paper does not imply.

## 8. `paritySumM7`, `norm_paritySumM7_le`, `paritySumM7_one`

`paritySumM7 q κ n = Σ_{χ ∈ nonprincipal q, χ(−1) = (−1)^κ} χ(n)` (M7R1Defs.lean 33-35;
`#print` confirms the filter `χ (-1) = (-1) ^ κ` with −1 : ZMod q and (−1)^κ : ℂ; `nonprincipal
q = univ.filter (· ≠ 1)`, Defs.lean 60-61 = line 67-68). This is the left side of Lemma lem:orth
(lines 1522-1529) at a = n, b = 1, since the paper's κ is defined by χ(−1) = (−1)^κ (line 181)
and Lean's `kappa χ = if χ(−1) = 1 then 0 else 1` (ExplicitFormula.lean 34-35) agrees
(`kappa_eq_of_parity`).

`paritySumM7_one`: for q ≥ 3 prime and κ ≤ 1, the sum at n = 1 is (q−1)/2 − 1_{κ=0}. Lemma
lem:orth at a = b = 1: ((q−1)/2)(1 + (−1)^κ·1_{1 ≡ −1 (q)}) − 1_{κ=0} = (q−1)/2 − 1_{κ=0} since 1
≢ −1 (mod q) for q ≥ 3. Correct, and consistent with the count: (q−3)/2 even and (q−1)/2 odd
non-principal characters, total q − 2.

`norm_paritySumM7_le`: for q ≥ 3 prime, κ ≤ 1, n ≥ 2: ‖Σ‖ ≤ 1 + ((q−1)/2)·1_{q−1 ≤ n} (real
comparison (q:ℝ)−1 ≤ n). From lem:orth: if q ∣ n every term is 0; otherwise |Σ| ≤
((q−1)/2)(1_{n≡1} + 1_{n≡−1}) + 1, the two indicators are disjoint for q ≥ 3 (1 ≢ −1), and for
n ≥ 2, n ≡ 1 forces n ≥ q+1 and n ≡ −1 forces n ≥ q−1; so the bound is implied by lem:orth
exactly as the record's Paper finding 1 says. Both statements are what the proof of lem:R1
uses at lines 2044-2045 and 2048-2050 ("sum over χ by parity with Lemma lem:orth (b = 1)",
"the coefficient (q−1)/2", "the term −1_{κ=0}").

## 9. `cM7`, `EchiM7`, `bcoef_one_M7`, `G1_eq_M7` (M7R1.lean 41-52, 179-258)

`bcoef_one_M7`: b(1) = 1 for θ > 0, P(1) = 1, q ≥ 2. Indeed b(1) = μ(1)P(log y/log y) = P(1)
provided log y ≠ 0, i.e. y = q^θ ≠ 1, i.e. q ≥ 2 and θ > 0; without these Lean's log y / log y
= 0/0 = 0 would give P(0) = 0 (a junk value), which the hypotheses exclude (record's point 5).
`cM7 θ P q j n` is β₀ with the n = 1 term removed (j = 0), β₁ (j = 1), β₂ (j = 2), as ℂ.
`EchiM7 = ℓ_κ²·Aser c₀ + 2ℓ_κ·Aser c₁ + Aser c₂` is the paper's Σ_{n≥2} χ(n)n^{−s}c_κ(n;s)
(lines 2037-2042, c_κ(1;s) = ℓ_κ²). `G1_eq_M7`: on Re s = 3/2, G₁(s) = (ℓ_{κ(χ)}(s)² +
E_χ(s))·w̃(s) for θ > 0, P(1) = 1, q ≥ 2, every χ mod q, every σ, T. This is the identity "the
integrand of R₁(χ) is Σ_n χ(n)n^{−s}c_κ(n;s)w̃(s), c_κ(1;s) = ℓ_κ²" with b(1) = 1. The `tsum`s on
the right are summable on Re s = 3/2 (`summableCoef_of_le_M7`, used inside the proof and again
by the consumer `R1_eq_M7`), so the identity is not a junk-value identity. `pp.parens`: ((ℓ²
+ E_χ) · w̃), as the record says.

## 10. `integrable_ell_sq_wtilde_M7`, `lineInt_ell_sq_wtilde_M7` (M7R1Shift.lean 229-254)

`lineInt (fun s => ell (kappa χ) q s ^ 2 * wtilde σ T s) (3/2) = ↑((2π)⁻¹ ∫ ellHalf (kappa χ)
q t ^ 2 · wR σ T t dt)` for q prime, χ ≠ 1, σ > 0, T > 0: the move of (2πi)⁻¹∫_{(3/2)}ℓ_κ²w̃
to Re s = 1/2 (lines 2059-2061), where it equals (2π)⁻¹∫ℓ_κ(1/2+it)²w(t)dt. `ellHalf κ q t`
is ℓ_κ(1/2+it) as a real number (`ell_half`, ContourDefs.lean 221-222; ℓ_κ(1/2+it) is real,
line 1500), `wR σ T t = Re w(t)` (w real on ℝ, line 256), `wtilde σ T s = w((s−1/2)/i)` (line
235). The identity is exact, as the record says, and the no-residue claim of the paper for κ =
0 (double pole of ℓ₀² against the double zero of w̃ at s = 1, lines 2060-2061) is what the
proof `m7B_shift` establishes through `Preg`. The integrand on the right is integrable
(`abs_integral_ellHalf_sq_sub_M7`, `integrable_mul_wR_sct`), so the real integral is genuine.

Minor points (documentation, both declared as Deviation 6 / the lint note): `T > 0` is
unused; `χ ≠ 1` and `q.Prime` enter only through `kappa χ ≤ 1` (the shift depends on κ, not
on χ). Harmless.

## 11. The weight integrals (M7R1Weight.lean, M7R1.lean 383-435)

`tailM7 σ T = 32√π·tailC 14·(1+T)^{14}·σ·e^{−1/(2σ²)}` is an explicit instance of Lemma 2.3(f),
∫_{|τ|>T+1}(1+|τ|)^j w ≪_j (1+T)^{4+j}σe^{−1/(2σ²)}, at j = 10 (lines 270-272); using j = 10 for
an integrand of growth (1+|t|)² only weakens the bound. `abs_ellHalf_sq_sub_le_M7`: |ℓ_κ(1/2+it)²
− L²| ≤ (log(|t|+2)+6)(2L + log(|t|+2)+6), from Lemma 2.4(c) |ℓ_κ(1/2+it) − L| ≤ log(|t|+2)+6
(line 1502, inherited `ellHalf_sub_Lq_le`); it is the paper's "ℓ_κ² = L²(1 + O(log(|t|+2)/L))"
for |t| ≤ T+1 (lines 2062-2064) made explicit. `abs_integral_ellHalf_sq_sub_M7` and
`abs_J_sub_M7` split at |t| = T+1 as the paper does (lines 2062-2067): |J_κ − 𝔪L²| ≤ (2L +
D₀)D₀·𝔪 + (2π)⁻¹·2(L+7)²𝒯. The paper's "ℓ_κ(1/2+it)² ≤ 4L²(1+|t|)²" for |t| > T+1 is replaced by
(L+7)²(1+|t|)² (`abs_ellHalf_le_sct`), which holds for all q ≥ 1 (the paper's 4L² needs L large;
"as q → ∞", not an error). `abs_J_le_M7` bounds the −1_{κ=0} term (line 2050-2052).
`norm_wtilde_three_half_le_M7`: ‖w̃(3/2+it)‖ ≤ 81e^{1/σ²}w(t) is Lemma 2.3(a) at x' = 3/2:
(2·max(3/2, −1/2))⁴ = 81, e^{(3/2−1/2)²/σ²} = e^{1/σ²} (lines 258-259, 2045-2046). All integrals
in these statements come with an `Integrable` conjunct or are of continuous functions times wR
with polynomial growth (`integrable_mul_wR_sct`), so none is a junk 0.

## 12. `exp_div_sigma_sq_M7`, `exp_inv_sigma_sq_le_M7` (M7Asymp.lean 19-42)

e^{c/σ²} = q^{c/ω²} for every real c and q ≥ 2. With σ = ωL^{−1/2}, c/σ² = cL/ω² and
e^{cL/ω²} = q^{c/ω²} needs only L = log q > 0 and ω > 0, i.e. q ≥ 2; so the identity holds
exactly, as the record's Paper finding 3 says. The paper (lines 352-353) writes "For q ≥ q₀ one
has ω ≤ L^{1/4}, so that e^{c/σ²} = q^{c/ω²} and e^{−c/σ²} ≤ e^{−cL^{1/2}}": the condition ω ≤
L^{1/4} is needed for the second consequence (ω² ≤ L^{1/2}), not for the identity; the paper's
sentence is correct as a whole and the record's remark "not an error" is fair. e^{1/σ²} ≤
q^{1/9} follows from ω ≥ 3. Minor point: the record (lines 90, 147) and M7Asymp.lean (lines 4,
18) cite line 2104 for the identity in the proof of Theorem 7.2; it is on line 2105 (line
2104 is "By Theorem thm:mellin and").

## 13. The eventual conditions (M7Asymp.lean 44-133; M7Moments.lean 474-516)

Each `∀ᶠ q in atTop` statement is a genuine "for all large q", and those with a T are
quantified "∀ T, 0 ≤ T → T ≤ L^A → ..." or "∀ T, InWindow A T₀ q T → ..." inside the eventual,
so uniformly in T in the window (record's point 7). `eventually_log_le_M7`: log(T+e⁴) + 6 ≤
ηL for all 0 ≤ T ≤ L^A, which is the paper's "O(log(T+e⁴)/L) = O(log(T+2)/L)" (line
2102-2103) being o(1) in the window. `eventually_seven_div_omega_sq_le_M7`: 7/ω² ≤ η (line
2112, "7/ω² → 0"). `eventually_pow_le_M7`: Kq^{1−δ}L^D ≤ ηq, the "each is o(q𝔪L^{−1})" with 𝔪
≥ T₀/2π (line 2111-2112; `le_mw_of_admissible`, WeightTail.lean 328-329, is Lemma 2.3(d)'s
T/2π ≤ 𝔪 under admissibility). `eventually_admissible_M7`: σ(q) admissible for every T in the
window, with the committed `Admissible` (WeightTail.lean 304-305: σ ≤ 1/2, σ ≤ 1/(4·cTwo), σ ≤
2T/5, (1+T)⁴e^{−1/(2σ²)} ≤ 1, `cTwo = 600`, WeightBounds.lean 35; the proof uses σ ≤ 1/2400
= 1/(4·600)), which is stronger than the paper's admissibility (c₂ ≈ 29.3), so the theorems
assuming it are not weakened by this choice (the WeightTail docstring says the same). The
seventeen conditions are collected in one `filter_upwards` (M7Moments.lean 497-516), each from
a named eventual lemma; I read all seventeen and each is a condition on q alone (with T
universally quantified inside where it occurs).

## 14. The hypothesis structures (vacuity)

`ZetaRHBounds` (ZetaRH.lean 65-109) against Lemma lem:zetaRH (lines 1082-1091): five fields,
one per clause, each "∀ ε ∈ (0,1/16] ∃ C ∀ s ...", the paper's C(ε). Truth under RH: (i)
`zeta_pm` is Titchmarsh (14.2.5)-(14.2.6), |ζ|^{±1} = O(t^ε) uniformly in σ ≥ 1/2+ε, for
1/2+ε ≤ σ ≤ 2, and |ζ(s)|, |1/ζ(s)| ≤ ζ(2) for σ ≥ 2; (ii) `deriv_bounds` by Cauchy on the disc
of radius ε about s (inside σ ≥ 1/2+ε; its points with |Im| < 2 have |Im| ≥ 2−ε and |z−1| ≥ 1/4,
where ζ^{±1} is bounded by continuity under RH), with (|t|+3+ε) ≤ 2(|t|+3) absorbed into C;
(iii) `logDeriv_bound` is the product of (i) and (ii); (iv) `compact_bounds` by continuity on
a compact set free of zeros (RH) and of the pole (|s−1| ≥ 1/4); (v) `inv_bounded_low`: 1/ζ is
bounded on {σ ≥ 1/2+ε, |t| ≤ 2} ∖ {1} since 1/ζ → 0 at s = 1 and → 1 as σ → ∞. The explicit
`riemannZeta s ≠ 0` conjuncts and `s ≠ 1` guard the Lean junk values ((0)⁻¹ = 0, `riemannZeta
1`) as the file header explains; `iteratedDeriv` is the genuine derivative on the open sets
used. The structure implies ζ ≠ 0 on Re s > 1/2 (`ZetaRHBounds.riemannZeta_ne_zero`), so it is
a consequence of RH and not weaker than RH on the half-plane; it is not provable without RH,
which is the paper's hypothesis. Not vacuous: satisfiable under RH by Titchmarsh §14.2.

`LindelofBounds` (S4Lindelof.lean 51-57) against Lemma lem:lindelof (lines 932-942), first
two clauses: one field "∀ ε ∈ (0,1/16] ∃ C ∀ K ≥ 2, ψ ≠ 1 mod K, (L(s,ψ) ≠ 0 on Re s > 1/2) → ∀
s with σ ≥ 1/2+ε, |L(s,ψ)|^{±1} ≤ C(K(|t|+3))^ε", the paper's C_L(ε) depending on ε only,
uniform in K, ψ and s. Truth: this is the standard Lindelöf-on-GRH bound (Titchmarsh's
Borel–Carathéodory argument with the convexity bound |L(s,ψ)| ≤ 10(K(|t|+1))^{1/2} on 1/2 ≤ σ
≤ 4 gives |log L(s,ψ)| ≤ ε log X + O_ε(1) on σ ≥ 1/2+ε, with absolute constants in the degree
1 case; e.g. Iwaniec–Kowalski Theorem 5.19), and for σ ≥ 2 both bounds hold with ζ(2). The
imprimitive case: a non-principal ψ mod K is induced by a primitive ψ* of conductor K* > 1 and
L(s,ψ) = L(s,ψ*)∏_{p∣K, p∤K*}(1 − ψ*(p)p^{−s}); the Euler factors vanish only on Re s = 0, so the
hypothesis is GRH for ψ*, and the factors and their inverses are bounded by ∏_{p∣K}(1 ±
p^{−1/2})^{±1} ≪_ε K^ε (the paper's κ(h) ≪_ε h^ε, line 930), so the bound is uniform in K
including imprimitive ψ, as the file header says. As a Prop the field is a true statement
without any hypothesis (it is conditional on the nonvanishing of each L(s,ψ) it bounds), so
every theorem taking `hL : LindelofBounds` is not vacuous. The remaining clauses (derivatives,
L'/L) are proved from it in `lemLindelof` (S4Lindelof.lean 97-118), as the paper's proof says
("Cauchy's formula on circles of radius ε"), for all j (the paper: j ≤ 3). Both structures
enter M7 only through `thmPrincipal`, `thm_cont` (ZetaRHBounds) and `propNonprincipal`
(LindelofBounds), as the record's "Hypotheses carried" lists.

## 15. The record's Deviations 1-6

1. Verified above (item 4): the three sources of the weakening are correctly named and the
   weakening is absorbed by `moments_M7`. 2. Verified (item 1). 3. ε = 1/16 for thm:principal
   (`hq₀P (1/16)`, M7Moments.lean 548), ε_n = min(1/16, (1/2−θ)/40) for prop:nonprincipal
   (line 459-460; `nonprincipal_pow_small_M7` needs ε_n ≤ (1/2−θ)/40, and then θ(1+13ε_n) + 1/2
   + 7ε_n + (1/2−θ)/4 ≤ 1 − (1/2−θ)(1 − 13.5/40 − 1/4) < 1 − (1/2−θ)/4: arithmetic re-done by
   hand, and kernel-checked at line 264), ε_c = min(1/2−θ,1/4)/6 for thm:cont (line 457-458),
   e^{1/σ²} ≤ q^{1/9} (line 556). The paper's "Fix ε with 8ε < 1/2 − θ" (line 2103) is its own
   choice for its own prop:nonprincipal exponent (1/2+θ+2ε, from y^{1+ε}q^{1/2+ε} with (1+θ)ε ≤
   2ε); Lean's choice serves Lean's weaker `propNonprincipal`. 4. "Main₂ is real" (line 2091)
   not used: `sum_S2_eq_M7` carries Re(Main₂ + E₂ + E'₂) and `s2_final_M7` bounds |Re z| ≤ ‖z‖
   (M7Moments.lean 216-218). 5. `RiemannHypothesisStrip` unused (line 518, `_`). 6. Unused
   `hT` in the two helper theorems (item 10). All six are accurate and none makes a statement
   weaker than the paper in a way its consumer cannot absorb.

## 16. The record's "Paper findings", line references and counts

"No error found in Lemma lem:R1 or in the proof of Theorem 7.2": I re-read lines 2028-2113
and agree. Checked in particular: the coefficient algebra of lines 2093-2099 (1 − (1/2 −
θ∫P) = 1/2 + θ∫P with log y = θL; −(1+J/θ) + 3(1/2 + θI₂ + J/(3θ)) − 2Q₂^{(0)} = 1/2 + 3θI₂ −
2Q₂^{(0)}), the no-residue claim at s = 1 for κ = 0 (ℓ₀² = (s−1)^{−2} + 2a₀(s−1)^{−1} + O(1)
against w̃ = (s(1−s))²·entire), the disjointness of the lem:orth indicators for q ≥ 3, that
each additive error of lines 2105-2111 is o(q𝔪L^{−1}) under 8ε < 1/2−θ and 7/ω² → 0 (the
lem:R1 term q^{1/ω²}L^{3A+2} = e^{L/ω²}L^{3A+2} = o(q/L) since L − L/(log L)² − (3A+3)log L →
∞), and that prop:Eprime's hypotheses T ≤ q, y < q hold in the window. Line references of
the record checked with `sed -n`/`grep -n`: Section 7 at 2026, lem:R1 2028-2034, proof
2036-2068, thm:moments 2070-2086, proof 2088-2113, "8ε < 1/2 − θ" at 2103, "Since 𝔪 ≥ T/2π"
at 2111, lem:orth 1522-1529, lem:stirling(c) 1500-1503: all correct. Two are off by one: β₂ is
on 2041 (record: 2039-2040) and e^{1/σ²} = q^{1/ω²} in the proof of 7.2 is on 2105 (record:
2104). Counts: seven files, 37+310+254+113+640+152+742 = 2248 lines (`wc -l`); 74 public
`theorem` lines in the seven files, 12 private in M7R1Series/M7R1Shift, 8 definitions
(`grep -c`): as the record says. With M7Final.lean the tree has 76 public M7 theorems (all
checked, item 17).

## 17. Axioms

`#print axioms` on all 76 public theorems of the eight M7 files (`review-scratch-F/
axAllF_out.txt`), and separately on `moments_M7`, `lemR1_M7`, `momentsInput_of_bounds`,
`theorem11_of_bounds`, `theorem11_of_RHbounds`, `momentsInput_of_RHbounds`,
`scalingConclusion_holds`, `theorem11_of_moments` and eleven others (`axF_out.txt`): every one
`[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, `native_decide` or `axiom` in
the M7 files or in `Paper1.lean`.

## Documentation points

1. PAPER1-M7.md does not mention `M7Final.lean` (`theorem11_of_RHbounds`,
   `momentsInput_of_RHbounds`), which is in the tree at ce388d2 and imported by the umbrella;
   its "What is left", item 1, is stale (WORKLOG 7268 records the addition). The record should
   be amended, or a note added, so that the trust boundary "Theorem 1.1 from `ZetaRHBounds` and
   `LindelofBounds` alone" is documented where the hostile review of the M7 statements is
   recorded.
2. M7R1Defs.lean line 28 and PAPER1-M7.md lines 83, 163: β₂ := Λ*log*b is on paper line 2041,
   not 2040 ("2039-2040" should read "2039-2041").
3. M7Asymp.lean lines 4, 18 and PAPER1-M7.md lines 90, 147: the identity e^{1/σ²} = q^{1/ω²} in
   the proof of Theorem 7.2 is on line 2105, not 2104.
4. PAPER1-M7.md line 37 ("the paper's '8ε < 1/2 − θ' after its renaming of ε" and "its
   exponents are 1+13ε, 1/2+7ε"): the paper's prop:nonprincipal (line 1041) has exponents
   1+ε, 1/2+ε and does not rename ε; the exponents 1+13ε, 1/2+7ε are those of the Lean
   `propNonprincipal` (M6c). The sentence should say that Lean's ε_n is chosen for Lean's
   weaker proposition.
5. M7Moments.lean header, line 6: "`ScalingConclusion`, the one statement of Section 4.5 not
   yet proved" is stale after the merge with M6f (`scalingConclusion_holds`).
6. `lineInt_ell_sq_wtilde_M7`, `integrable_ell_sq_wtilde_M7`: unused `hT : 0 < T` (declared,
   Deviation 6); `χ ≠ 1` and `q.Prime` are used only through `kappa χ ≤ 1`. A statement in κ
   alone would be the natural one; not required.
7. The record's statement table (line 82) describes `lemR1_M7`'s first error term as "the
   paper's relative error with an explicit constant"; strictly it is (q−1)𝔪(2L + D₀)D₀, which
   is the paper's O((q−1)𝔪L log(T+2)) only when D₀ ≤ L, i.e. in the window for large q. The
   docstring of `lemR1_M7` (M7R1.lean 565-574) is accurate; the table could say "in the
   window".

## What was not checked

* The proofs (kernel-checked; outside the brief), except where a proof had to be read to
  locate the source of a declared deviation (`tail_sum_le_M7`, `abs_J_sub_M7`) or to see the
  unfolded form of an inherited definition (`G1`, `beta0M7`'s coercion).
* The inherited statements that `moments_M7` consumes (`contour_identity_strong`, `split_one`,
  `split_two`, `thmPrincipal`, `thm_cont`, `propNonprincipal`, `Eprime_a1_le`, `Eprime_a2_le`,
  `Kcal_le_q_rpow'`, `le_mw_of_admissible`, `lam_eq_of_Q2`, `Q1_zero_admissible`,
  `orth_nat`, `sum_nonprincipal_parity`, `ellHalf_sub_Lq_le`, `abs_integral_mul_wR_le_sct`,
  `norm_wtilde_le_wR`) were read only for their quantifier structure and for the question
  whether `moments_M7` uses them in a form stronger than the paper's corresponding statement
  (it does not); their own fidelity belongs to the groups of M3-M6. Likewise the field
  `MomentsInput.moments` and `Theorem11`/`Theorem11Conclusion`, `S1`, `S2`, `mw`, `w`, `ell`,
  `ellHalf` were checked against the paper only to the extent needed to read the M7 statements
  (they agree with lines 189-192, 229-237, 346-369, 2075-2076); their full review is M1-M3c's.
* The private helper lemmas (`m7A_*`, `m7B_*`) and the internal lemmas of M7Moments.lean
  (`absorb_*`, `*_small_M7`, `s1_final_M7`, `s2_final_M7`, `s2_identity_M7`, `window_sq_le_M7`,
  `rpow3_le_M7`), which state no result of the paper: only their axioms were checked.
* The build itself (`lake build`) was not re-run; the oleans in the worktree's `.lake` were
  used as found. The lint warnings listed in the record (line 110) were not reproduced.
* Whether `ZetaRHBounds` and `LindelofBounds` can be derived in Lean from `RiemannHypothesis`
  / `DirichletLZerosOnLine` (Titchmarsh §14.2): outside M7 and outside this review; only their
  truth as mathematical statements was examined.
