Status: 2026-12-10 16:10 CET, by Claude (Fable subagent) for Fredrik. Milestone M1 of the Lean formalization of paper 1, approved by Fredrik on 10 December 2026 ("Ja, kör M1"). Not committed; not yet reviewed by anyone. The mathematics below is a candidate until a separate hostile check; a statement-fidelity review of `Theorem11` and `Paper1Inputs` by another agent is the next step.

# Paper 1 in Lean 4, milestone M1: statement, bridge, inputs, assembly, algebra

Paper: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition, 2647 lines); all line numbers below refer to it. Scoping study: `formalization-scoping-paper1-2026-12-09.md`. Code: `lean/ZetaGap/ZetaGap/Paper1/` (11 files, 1946 lines including the umbrella `ZetaGap/Paper1.lean`), imported from `ZetaGap.lean`.

## Summary

| Deliverable | Where | State |
| --- | --- | --- |
| GRH statements of the Lean proof, verbatim | `Paper1/GRHStatements.lean` | 4 `def ... : Prop`, byte-identical def text to grh-lean's `Statements.lean`, in `namespace ZetaGap.Paper1`; elaborate at our pin |
| Theorem 1.1 as a Prop | `Paper1/Statement.lean` | `Theorem11 : Prop := DirichletLZerosOnLine → Theorem11Conclusion`; docstring maps every clause to the paper |
| Zero-count definitions | `Paper1/Defs.lean` | `IsZero`, `zerosUpTo`, `mult`, `N`, `Ns`, `nonprincipal`, plus weight, mollifier, S₁, S₂, λ, C_s, P_θ |
| Unconditional sanity facts | `Paper1/Statement.lean` | q prime ⇒ `(nonprincipal q).card = q − 2`; `zerosUpTo χ T` finite for χ ≠ 1; `mult ≥ 1` at a zero; `Ns ≤ N` — all proved |
| GRH bridge | `Paper1/GRHBridge.lean` | the paper's three forms (lines 88-94) as Props, each derived from `DirichletLZerosOnLine` |
| Hypothesis boundary | `Paper1/Inputs.lean` | `structure Paper1Inputs : Prop`, 9 fields, each with the paper's statement and the rendering's shape in its docstring |
| Assembly | `Paper1/Assembly.lean` | `propConclusion_of_inputs : Paper1Inputs → DirichletLZerosOnLine → PropConclusion θ P` (Theorem 7.6) and `theorem11_of_inputs : Paper1Inputs → Theorem11` |
| Lemma 7.3 (inequality), Cor. 7.4 arithmetic | `Paper1/CauchySchwarz.lean`, `Assembly.lean` | weighted Cauchy–Schwarz for finite sums and for `tsum`, the two-stage sum over characters, S₂ > 0 from λ ≥ 1/12 |
| Lemma 7.5 at P_θ | `Paper1/Proportion.lean` | C_s(θ,P_θ) = 1 − (1+θ)^{-3}; at θ = 1/2: 𝒜 = 19/24, λ = 57/64, C_s = 19/27; λ ≥ 1/12; C_s < 1; the choice of θ in the proof of Theorem 1.1 |
| Standing assumptions | `Paper1/Standing.lean` | σ(q) > 0 and σ(q) → 0 (lines 349-353) |
| Lemmas 4.1, 4.2, 5.3 | `Paper1/CharacterSums.lean` | all proved (Lemma 4.1 in both forms and the case q ∣ n) |
| Prop. 4.16 | `Paper1/Residues.lean` | residue model (coefficient extraction); Q₁^{(0)} for every P; Q₂^{(0)} at P_θ; the two coefficient identities of the proof of Theorem 7.2 |

Counts: 84 theorems, 55 definitions/structures (including the 4 copied GRH statements and `Paper1Inputs`), 0 `sorry`, 0 `axiom`.

Build line (from `lake build` in `lean/ZetaGap`, PATH with `~/.elan/bin`, toolchain v4.33.0-rc2, Mathlib v4.33.0-rc2 unchanged): `Build completed successfully (8808 jobs)`.

Axioms: `#print axioms` on each of the 84 theorems (a scratch file importing `ZetaGap.Paper1`, run with `lake env lean`) prints `[propext, Classical.choice, Quot.sound]` for every one; no other axiom appears.

Greps (run over `lean/ZetaGap/ZetaGap/Paper1/` and `ZetaGap/Paper1.lean`): `sorry`, `admit`, `native_decide` — no occurrence (the comments avoid the words); `^axiom` and ` axiom ` — no declaration (the word occurs only in the docstring of `Paper1Inputs` saying there are none, and in "`#print axioms`").

Files changed outside `Paper1/`: `ZetaGap.lean` (one import line), `NOTICE` (one entry, repository root; the project has no separate NOTICE under `lean/ZetaGap`), `README.md` (M1 paragraph and counts). Toolchain, Mathlib pin, lakefile, manifest and every other existing file are untouched. Nothing from the downloaded directories was imported, built or run; only grh-lean's `Statements.lean` was read.

## The GRH statements

`Paper1/GRHStatements.lean` copies the four definitions of `grh-compact/src/Statements.lean` (lsernau/grh-lean, commit 72fead10, Copyright 2026 Anthropic, PBC, Apache-2.0): `RiemannZetaZerosOnLine`, `DirichletLNonvanishingRightOfHalf`, `DirichletLZerosOnLine`, `PrimitiveDirichletLZerosOnLine`. Check performed: the text of the four `def`s, extracted from both files (`awk '/^def /,/^$/'` on ours, the source minus its `import` line), is identical by `diff`. The only local change is the enclosing `namespace ZetaGap.Paper1` (so that a future capstone importing grh-lean's `Statements` has no name clash) and comments. `DirichletCharacter.LFunction`, `DirichletCharacter.IsPrimitive` and `riemannZeta` exist at our pin with the same names and the file elaborates; no stop was needed. The file imports `Mathlib` as the source does.

## Theorem 1.1 as a Prop: clause map

`Theorem11Conclusion` (Statement.lean) is

```
∀ A T₀ : ℝ, 1 ≤ A → 0 < T₀ → ∀ ε > 0, ∃ Q₀ : ℕ,
  ∀ (q : ℕ) [NeZero q], q.Prime → Q₀ ≤ q → ∀ T : ℝ, InWindow A T₀ q T →
    (∀ χ ∈ nonprincipal q, (zerosUpTo χ T).Finite) ∧
    (19/27 − ε) * Σ_{χ ∈ nonprincipal q} (N χ T : ℝ) ≤ Σ_{χ ∈ nonprincipal q} (Ns χ T : ℝ)
```

and `Theorem11 := DirichletLZerosOnLine → Theorem11Conclusion`.

| Paper (lines 66-82) | Formal |
| --- | --- |
| "Let q ≥ 3 be a prime" / "as q → ∞ through the primes" | `q.Prime`, `Q₀ ≤ q` (Q₀ ≥ 3 is forced by the proof) |
| "χ runs over the q − 2 non-principal characters modulo q" | `nonprincipal q = Finset.univ.filter (· ≠ 1)`; `card_nonprincipal : q.Prime → card = q − 2` |
| "zeros ρ = β+iγ of L(s,χ) with 0 < β < 1 and \|γ\| ≤ T" | `IsZero χ ρ := LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1`; `zerosUpTo χ T := {ρ \| IsZero χ ρ ∧ \|ρ.im\| ≤ T}` with Mathlib's `DirichletCharacter.LFunction` (the continuation) |
| "counted with multiplicity" | `mult χ ρ := analyticOrderNatAt (LFunction χ) ρ`; `N χ T := ∑ᶠ ρ ∈ zerosUpTo χ T, mult χ ρ` |
| "the number of those that are simple" | `Ns χ T := {ρ ∈ zerosUpTo χ T \| mult χ ρ = 1}.ncard` |
| "Fix A ≥ 1 and T₀ > 0" | outermost `∀ A T₀, 1 ≤ A → 0 < T₀` |
| "≥ (19/27 − o(1))", "o(1) depends only on q, A and T₀" | `∀ ε > 0, ∃ Q₀` before `∀ q`: Q₀ depends on A, T₀, ε only |
| "uniformly for T₀ ≤ T ≤ (log q)^A" | `∀ T, InWindow A T₀ q T` (`T₀ ≤ T ∧ T ≤ Real.log q ^ A`, real power) after `∃ Q₀` and `∀ q` |
| "Assume the generalised Riemann hypothesis" | `DirichletLZerosOnLine →`, the theorem Remark 9.1 names (lines 2408-2418) |
| (implicit) N(T,χ) is a finite count | the conjunct `(zerosUpTo χ T).Finite`, proved unconditionally in `zerosUpTo_finite` (zeros of a non-zero entire function in a compact box); kept in the statement against the junk value `∑ᶠ = 0` on an infinite support |

Junk values. `mult` is 0 when L ≡ 0 near ρ or L is not analytic at ρ; `one_le_mult_of_isZero` proves this never happens for χ ≠ 1 (L(2,χ) ≠ 0 and the identity theorem). `Ns` uses `ncard`, which is 0 on an infinite set; that can only make the inequality harder. `Ns_le_N` is proved. `PropConclusion θ P` is the same statement with `Cs θ P` in place of 19/27 (Theorem 7.6).

## The GRH bridge (`GRHBridge.lean`)

| Paper, lines 88-94 | Prop | Derived from `DirichletLZerosOnLine` by |
| --- | --- | --- |
| (1) "for the characters modulo q, that every zero is 1/2 + iγ with γ real" | `ZerosOnLineMod q` | instance N := q (`zerosOnLineMod_of_grh`) |
| (2) "for the primitive characters ψ of conductor K with 1 < K ≤ q^θ, that L(s,ψ) ≠ 0 for Re s > 1/2" | `NonvanishingRightOfHalfPrimitive K` (one conductor K > 1; the range K ≤ q^θ is imposed in `moments`) | Re s < 1: a zero would lie on the line; Re s ≥ 1: Mathlib `LFunction_ne_zero_of_one_le_re` (ψ ≠ 1 since conductor K > 1) |
| (3) "the Riemann hypothesis" | `RiemannHypothesisStrip` (zeros of ζ in the strip on the line) and `riemannZeta_ne_zero_of_half_lt_re` (the form Section 4.5 uses: 1/ζ holomorphic on Re s > 1/2) | Mathlib `LFunction_modOne_eq` (N := 1), `riemannZeta_ne_zero_of_one_le_re` |

Also recorded: form (2) follows directly from the half-plane form `DirichletLNonvanishingRightOfHalf` (`nonvanishingRightOfHalfPrimitive_of_nonvanishing`). The study's claim that the half-plane form alone suffices for all three (via the functional equation) was not formalized: the paper cites the on-the-line form, which is the hypothesis of `Theorem11`.

## `Paper1Inputs`: the fields and their sources

Every field is quoted from the paper in its docstring. Shapes: "≪" and "O(·)" are ∃-constants; "o(1)" and "for q ≥ q₀" are "∀ ε > 0, ∃ Q₀, ∀ q ≥ Q₀"; thresholds depend only on what the paper allows (θ, P, A, T₀, ε). Nothing is stronger than the paper proves; two fields are weaker, as marked.

| Field | Paper | Statement rendered | Shape / deviation |
| --- | --- | --- | --- |
| `weight_pos` | Lemma 2.3(a), line 256 | w real and positive on ℝ, for 0 < σ ≤ 1, T > 0 | positivity of `wR σ T t := (w σ T t).re` |
| `weight_le` | Lemma 2.3(c), line 262 | w ≤ 1 + c₂σ on ℝ | ∃ c₂ ≥ 0 (c₂ is the constant of Def. 2.2) |
| `mw_asymp` | Lemma 2.3(d), lines 264-265 | 𝔪(w) = (T/π)(1 + O(σ + σ/T)) for σ admissible | ∃ C ≥ 0; "σ admissible" rendered as "q ≥ Q₀(A,T₀)" per the standing assumptions, line 355 |
| `moments_summable` | lines 371-376 | "The series converge absolutely" (S₁(χ), S₂(χ)) | `Summable` of the two series, for every θ, P, T, prime q, χ ≠ 1 |
| `moments` | Theorem 7.2, lines 2070-2086 | S₁(w) = (q−2)𝔪(w)L²(1/2 + θ∫P + O(log(T+2)/L) + o(1)), S₂(w) likewise with L³λ(θ,P) | hypotheses = forms (2) and (3); O(log(T+2)/L) + o(1) rendered as ε (as the proof of Theorem 7.6 does, line 2246); equalities read in ℂ |
| `simple_form` | Lemma 7.3, lines 2116-2118 and 2127-2129 | under form (1): S₁(χ) = Σ_{ρ simple} w(γ)L'M, S₂(χ) = Σ_{ρ simple} w(γ)\|L'M\|², the series summable | the analytic content of Lemma 7.3 (conjugation symmetry, L'(ρ) = 0 at multiple zeros, w̃(ρ) = w(γ)); the inequality of Lemma 7.3 is proved, not assumed |
| `tail` | (7.4), lines 2224-2227 | Σ_χ Σ_{\|γ\|>T} w(γ) ≤ (b'σ/π)(q−2)(L + log(T+3) + 8) + O(σq^{1/(16ω²)}L²) | WEAKER: the uniform o(1) form the proof of Theorem 7.6 reduces it to (lines 2247-2249): ≤ ε(q−2)TL for q ≥ Q₀(A,T₀,ε); plus summability of the tail series |
| `count_upper` | (7.5), lines 2232-2235 | Σ_χ N(T,χ) ≤ (q−2)(T/π)L(1 + O(δ_σ/T₀ + σ + log(T+2)/L)) + O((1+T)q^{1/(4ω²)}L²) | WEAKER: the uniform o(1) form of lines 2244-2249: ≤ (1+ε)(q−2)(T/π)L for q ≥ Q₀(A,T₀,ε) |

Not fields (proved instead): finiteness of `zerosUpTo` (the study listed it as a counting-bound input); σ(q) → 0 (`tendsto_sigma`, from log L ≤ 4L^{1/4}, Mathlib `Real.log_le_rpow_div`); the Cauchy–Schwarz inequality of Lemma 7.3; λ ≥ 1/12 and S₂(w) > 0 (Cor. 7.4); the numerator splitting (7.3), lines 2204-2212; the ε-bookkeeping of the assembly, lines 2237-2249; the choice of θ, lines 2252-2258.

M2 discharges `tail` and `count_upper` (Section 6, Corollary 6.3, plus the elementary reduction to the o(1) forms, which the fields' docstrings spell out). `weight_pos`, `weight_le`, `mw_asymp` belong with Lemma 2.3 (M4), `moments` with Sections 2-5 and Lemma 7.1 (M4-M6), `simple_form` and `moments_summable` with the conjugation symmetry and the local zero count (M2 or M4).

## The assembly (`Assembly.lean`), by paper location

* `exists_delta`: given the target ε, the tolerance δ for the inputs, by continuity at δ = 0 of the assembled expression (whose value at 0 is C_s = a²/λ, a := 1/2 + θ∫P).
* `Wsimple_le_split` (lines 2204-2212): per character, Σ_{ρ simple} w(γ) ≤ (1 + c₂σ)·N_s(T,χ) + Σ_{\|γ\|>T} w(γ), by splitting the `tsum` at the finite set of simple zeros with \|γ\| ≤ T.
* `endgame` (lines 2237-2249): the real-number assembly from ‖S₁‖² ≤ W·S₂ (Cauchy–Schwarz), the moment bounds, the splitting, the tail and the denominator, to (C_s − ε) ΣN ≤ ΣN_s.
* `propConclusion_of_inputs` (Theorem 7.6): takes the fields at tolerance δ, the bridge for the three GRH forms, `tendsto_sigma` for σ ≤ δ and σ ≤ 1, and composes. The case a = 0 (C_s = 0) is handled first; otherwise the argument runs with \|a\| (the paper's \|S₁(w)\|² does not need the sign of a).
* `theorem11Conclusion_of_prop` (lines 2252-2258) and `theorem11_of_inputs`.

## Differences between the paper and the formal text (for the fidelity review)

1. Hypothesis form. `Theorem11` assumes `DirichletLZerosOnLine` (Remark 9.1), not "GRH" in any other form. The capstone on grh-lean would discharge it with `LFunction_eq_zero_re`.
2. Finiteness conjunct in the conclusion (see above); the paper leaves it implicit.
3. o(1) and uniformity as ε/Q₀ with the quantifier order of the table above; `(log q)^A` is the real power `Real.log q ^ A`.
4. χ̄ is `χ⁻¹`; τ(χ̄) is `gaussSum χ⁻¹ ZMod.stdAddChar` (`ZMod.stdAddChar a = e(a/q)`); L(s,χ̄) is `LFunction χ⁻¹`. Lemma 4.1 is stated in `ZMod q` with k̄ = k⁻¹ and the indicator "q ∤ n" as n ≠ 0.
5. S₁(χ), S₂(χ) (Defs.lean) are `tsum`s over the subtype of zeros in the strip, with the multiplicity `mult χ ρ` as an explicit factor, `wtilde (sigma q) T ρ`, and L'(ρ,χ) = `deriv (LFunction χ) ρ`; M(s,χ) sums over 1 ≤ n ≤ ⌊y⌋ with b(n) as in line 225-226.
6. w is defined as the paper's complex integral (Def. 2.2) and `wR` is its real part on ℝ; `mw` is (2π)^{-1} times the Bochner integral of `wR` over ℝ. The realness of w on ℝ is not used (only `wR` enters Section 7).
7. `tail`, `count_upper` are in the weaker o(1) form; `moments` has ε in place of O(log(T+2)/L) + o(1) (equally strong on the window up to the rate, which nothing uses).
8. `weight_le` adds c₂ ≥ 0, `mw_asymp` adds C ≥ 0 (harmless).
9. Lemma 7.3: the two analytic sentences are the field `simple_form`; the Cauchy–Schwarz step is proved for `tsum`s (`norm_tsum_mul_sq_le`, by limits of the finite case) and the sum over characters (`norm_sum_sq_le_of_sq_le`).
10. Lemma 7.5: only the value at P_θ is formalized; the maximality over P is not (not needed for Theorem 1.1, line 2253). P(0) = 0, P(1) = 1 is `AdmissibleP`.
11. Prop. 4.16: the iterated residues are modelled as coefficient extraction, `Res_{z=0} z^k e^{cz} = [z^{-1-k}] e^{cz}` (`resExp`, `expCoeff`), the generating functions multiplied out into the finite monomial sums the paper's proof itself uses (lines 1383-1393), and 1/(w(w+w')) expanded as Σ_n (−1)^n w'^n w^{-n-2}, truncated at n = i' (`H2res_eq_zero_of_lt`, `sum_H2res_extend` show the truncation is exact). Proved: Q₁^{(0)} = P(1)/2 − θ∫P for every real polynomial P and θ ≠ 0 (`Q1_zero`); Q₂^{(0)} at P = P_θ (`Q2_zero_Ptheta`, explicit computation); the coefficient identities 1 − Q₁^{(0)} = 1/2 + θ∫P and 1/2 + 3θ∫P² − 2Q₂^{(0)} = λ at P_θ (lines 2095-2099). NOT proved: Q₂^{(0)} for general P (the Beta-integral and Taylor-sum evaluation of the six families, lines 1383-1418). Nothing in the chain to Theorem 1.1 consumes it (λ(θ,P) is defined by its formula in Theorem 7.2). Outside Lean, the model was evaluated in exact rational arithmetic (Python `fractions`) against the closed form for P_θ at θ = 1/2, 1/3, 2/7 and for random cubic and quartic P with P(1) = 1: equal in every case.
12. Lemma 5.3, odd part: the hypothesis q ∤ a is dropped (both sides vanish for a = 0).
13. Lemma 4.2 is stated for integers n, k̄, q̄ and naturals k, q > 0 with `Int.ModEq` hypotheses and `e x := exp(2πix)` on ℝ.

## Findings (places where the paper looked wrong while formalizing)

None. Every statement formalized held as written. Two remarks, not errors:

* Line 2096: the S₁ coefficient "1 − (1/2 − θ∫P) = 1/2 + θ∫P" uses P(1) = 1 through Q₁^{(0)} = P(1)/2 − θ∫P; for a general P the first term is P(1)/2 (`Q1_zero`). The paper's P is admissible, so this is consistent.
* Theorem 7.6 (line 2189) allows every admissible P, including P with 1/2 + θ∫₀¹P ≤ 0; the proof goes through with \|1/2 + θ∫P\| (the formal proof treats a = 0 separately and uses \|a\| otherwise). C_s(θ,P) = (1/2 + θ∫P)²/λ is unaffected.

## What was not done / stops

* No stop on the GRH statements (all names exist at our pin).
* Not formalized, by design of M1: the general-P case of Q₂^{(0)} (Prop. 4.16), the maximality half of Lemma 7.5, the derivation of forms (1) and (3) from the half-plane form (needs the functional equation).
* Linter warnings: in the final build the only warnings on the new files are the Mathlib header-style linter's remarks on the umbrella `ZetaGap/Paper1.lean` (the same remarks it makes on the existing own files, e.g. `BbarBound.lean`); the eleven files under `Paper1/` build without warnings. The build log's one line containing "error" is the pre-existing linter remark on `Upstream/Analytic/Stirling.lean:61`, reported as a warning.

## Verification commands

```
cd lean/ZetaGap && export PATH=$HOME/.elan/bin:$PATH
lake build                                   # Build completed successfully (8808 jobs)
grep -rn 'sorry\|admit\|native_decide' ZetaGap/Paper1 ZetaGap/Paper1.lean    # nothing
grep -rn '^axiom\| axiom ' ZetaGap/Paper1 ZetaGap/Paper1.lean                # no declaration
# axioms: a scratch file with `import ZetaGap.Paper1` and one
# `#print axioms ZetaGap.Paper1.<name>` per theorem, run with `lake env lean`
```

## Judgement on M2 (Section 6 zero counts)

Ready to start, with the targets now fixed as the fields `tail` and `count_upper` (plus `moments_summable`/`simple_form` if the local zero count is done at the same time). M2's content is Proposition 6.1 (explicit formula for (H)-weights, Appendix B), Proposition 6.2 (family average, orthogonality — `sum_even_characters`/`sum_odd_characters` and the new Lemma 5.3 cover the character side) and Corollary 6.3, then the reduction to the o(1) forms, which needs only σ → 0 (done) and the growth facts of log on the window (lines 2244-2249; elementary, `Real.log_le_rpow_div` suffices). The weight w is defined concretely (Def. 2.2), so Lemma 2.3(b), (e) for W_in, W_out are genuine proof obligations in M2, as is the X-form of the functional equation for ℓ_κ(1/2 + it); the vendored `localCountChi_uniform_proof` and `LSeam_of` in `Upstream/ThmE` are the right starting points. The study's size estimate (6,000-10,000 lines, 3-5 weeks) stands; M1 came in at 1,946 lines in one session, below the study's 3,000-5,000, because the inputs were stated in o(1) form where the paper itself reduces to it.

## After the hostile statement review (PAPER1-M1-HOSTILE.md)

Verdicts: Theorem11 HOLDS; GRH hypothesis and bridge HOLD; algebraic core HOLDS; Paper1Inputs FAILED on `tail` and `count_upper`; provenance HOLDS WITH MINOR POINTS.

Applied by the coordinator (checked against paper lines 2199-2202 and 2229-2231 and against grh-lean's grh-compact/NOTICE):
- `tail` and `count_upper` now carry the hypothesis `ZerosOnLineMod q` (after `Q₀ ≤ q`). Without it they were stronger than what the paper proves, since the paper obtains (7.4) and (7.5) from Corollary 6.3 only for zeros on the line, where W̃(ρ) = W(γ) ≥ 0. The statement above that no field is stronger than the paper proves was false for these two fields before this change. Assembly passes the `hZ` already in scope. Theorem11 is unchanged.
- GRHStatements.lean header and the root NOTICE now state that the statements are Alpöge's, taken unchanged by grh-lean (grh-lean's NOTICE quoted), as Apache 2.0 §4(d) asks.

Not applied (recorded): `moments_summable` is not used by the assembly (a dead field, harmless to soundness); `moments_summable` and `simple_form` quantify over all real T and all θ, P, which the paper's statements cover only in its range (to be narrowed when M2/M3 discharge them); `moments` states forms (2),(3) per q (justified by Section 4.4).

Re-check: lake build green (8808 jobs); #print axioms theorem11_of_inputs, propConclusion_of_inputs = [propext, Classical.choice, Quot.sound].
