Status: 2026-12-10 16:23 CET, hostile statement-fidelity review of commit 4f4127a (paper 1, Lean milestone M1), by Claude (Fable subagent) for Fredrik. Read-only: no file of the milestone was changed. Proofs were not re-verified (kernel-checked, axioms propext/Classical.choice/Quot.sound per the record); this review compares the formal statements with the TeX of `after-grh/paper1-arxiv/cgg-family-arxiv.tex` and checks the trust boundary and the provenance notices. No Lean scratch file was needed: every finding below is visible from the statements themselves.

# Paper 1, M1: hostile review of statement fidelity and trust boundary

## Verdicts

| Item | Verdict |
| --- | --- |
| 1. `Theorem11` is Theorem 1.1 | HOLDS |
| 2. GRH hypothesis and bridge | HOLDS |
| 3. `Paper1Inputs` | FAILS on two fields (`tail`, `count_upper`: stated without the GRH hypothesis under which the paper derives them); the other seven HOLD, with minor points |
| 4. Algebraic core | HOLDS |
| 5. Licensing/provenance hygiene | HOLDS WITH MINOR POINTS |

Nothing found makes `Theorem11` vacuous, trivially true, or weaker than the paper's claim; `Paper1Inputs` is satisfiable (every field is a true statement given that GRH holds, which the capstone supplies). The failure is one of provenance: two fields are not implied by what the paper proves, and as stated M2 cannot discharge them from the paper.

## 1. `Theorem11` (Statement.lean:45-63, Defs.lean:22-76)

Checked clause by clause against lines 66-82.

* Quantifiers. `∀ A T₀, 1 ≤ A → 0 < T₀ → ∀ ε > 0, ∃ Q₀, ∀ q prime ≥ Q₀, ∀ T, InWindow A T₀ q T → ...`. Q₀ depends on A, T₀, ε only; T is quantified after Q₀, so the bound is uniform in T on the window. This is equivalent to the paper's "o(1) depends only on q, A and T₀, uniformly for T₀ ≤ T ≤ (log q)^A" (define η(q) := sup over the window of (19/27 − ΣN_s/ΣN); the ε-Q₀ form says η(q) → 0). Not weaker, not stronger.
* Window. `InWindow A T₀ q T := T₀ ≤ T ∧ T ≤ Real.log q ^ A` (real power). Non-empty for all large q, so the statement is not vacuous through an empty window. T > 0 on the window.
* Modulus and characters. `q.Prime`; `nonprincipal q = Finset.univ.filter (· ≠ 1)` over `DirichletCharacter ℂ q`; `card_nonprincipal` gives q − 2 (line 67). Complex-valued, as in the paper.
* Zeros. `IsZero χ ρ := LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1` with Mathlib's `DirichletCharacter.LFunction` (the analytic continuation, entire for χ ≠ 1). The open strip excludes the trivial zeros (Re s ≤ 0, including s = 0 for even χ, Lemma 2.1(a)) exactly as lines 69-70 do; s = 1 is not a zero. For q prime every non-principal χ is primitive, so no Euler-factor zeros arise. `zerosUpTo χ T` uses `|ρ.im| ≤ T` (closed), as the paper.
* Multiplicity. `mult χ ρ := analyticOrderNatAt (LFunction χ) ρ` = `(analyticOrderAt ...).toNat`; the junk values (0 when L ≡ 0 near ρ or L not analytic at ρ) are excluded for χ ≠ 1 by `one_le_mult_of_isZero` (L(2,χ) ≠ 0, identity theorem). `N χ T` is a `finsum` over a set proved finite (`zerosUpTo_finite`); the finiteness conjunct in the conclusion is redundant but harmless. `Ns` is `ncard` of the simple zeros (order exactly 1); `Ns_le_N` proved. "Simple" = analytic order 1, which is the paper's meaning.
* Inequality. `(19/27 − ε) ΣN ≤ ΣN_s` in ℝ; the paper's `ΣN_s ≥ (19/27 − o(1)) ΣN`. Degenerate ΣN = 0: both trivially true; no division.
* Hypothesis. `Theorem11 := DirichletLZerosOnLine → Theorem11Conclusion` matches "Assume GRH. Fix A, T₀. ...".

Counter-readings tried and rejected: (i) Q₀ chosen so that no prime or no T qualifies — impossible, infinitely many primes and the window grows; (ii) `mult` junk making every zero "simple" or N = 0 — excluded by `one_le_mult_of_isZero` and `zerosUpTo_finite`; (iii) `Ns` junk (`ncard` of an infinite set = 0) — only makes the inequality harder, and the set is finite anyway; (iv) a reading in which Q₀ may depend on T — excluded by the binder order.

No finding.

## 2. The GRH hypothesis and the bridge (GRHStatements.lean:49-51, GRHBridge.lean)

* `DirichletLZerosOnLine`: "for every N ≥ 1, every χ mod N, every s with 0 < Re s < 1, L(χ,s) = 0 → Re s = 1/2". Verbatim the statement of Remark 9.1 (lines 2408-2418) and byte-identical to grh-lean's def (checked against the local clone at commit 72fead10 and against the archive's `src/Statements.lean`). For imprimitive or principal χ Mathlib's `LFunction` differs from the primitive L-function by Euler factors whose zeros lie on Re s = 0, outside the strip, so the Prop is equivalent to classical GRH; it is not a statement that could fail on a Mathlib convention.
* Form (1) `ZerosOnLineMod q` (lines 88-91): every zero in the strip of every χ mod q has Re = 1/2. Direct instance.
* Form (2) `NonvanishingRightOfHalfPrimitive K` (lines 91-93): for primitive ψ mod K, L(ψ,s) ≠ 0 for Re s > 1/2. The range 1 < K ≤ q^θ is imposed in `moments` (Inputs.lean:77-78), as the paper's Section 4.4 needs. Derivation: Re s < 1 from the hypothesis, Re s ≥ 1 from Mathlib, using ψ ≠ 1 (conductor K > 1; `IsPrimitive := conductor = n`).
* Form (3) `RiemannHypothesisStrip` (lines 93-94) via `LFunction_modOne_eq`; the half-plane corollary `riemannZeta_ne_zero_of_half_lt_re` is the form Section 4.5 uses (1/ζ holomorphic on Re s > 1/2).

The three Props are the paper's three uses. No finding.

## 3. `Paper1Inputs` (Inputs.lean)

### 3a. FAILS: `tail` (Inputs.lean:116-119) and `count_upper` (Inputs.lean:127-129) lack the GRH hypothesis the paper uses to derive them

Problem. The docstrings cite (7.4) (lines 2224-2227) "from Lemma 2.3(b) and Corollary 6.3(b)" and (7.5) (lines 2232-2235) "from Corollary 6.3(a)". Corollary 6.3 is indeed "without hypothesis on the zeros" (line 1973), but it bounds Σ_χ Σ_ρ W̃(ρ), the weight evaluated at the complex zero. The two displayed bounds (7.4), (7.5) are about Σ w(γ) and Σ 1_{|γ|≤T}, and the paper gets from one to the other only through the sentence at lines 2199-2202: "every zero is 1/2 + iγ with γ real; then W̃(ρ) = W(γ) ≥ 0 for W = w, W_in, W_out". Off the line W̃_in(ρ), W̃_out(ρ) are complex (of modulus up to e^{(β−1/2)²/σ²} = q^{O(1/ω²)}), so neither "w ≤ W_out off [−T,T] ⇒ Σ_{|γ|>T} w(γ) ≤ Σ_ρ W̃_out(ρ)" (line 2223) nor "W_in ≥ 1_{[−T,T]} ⇒ Σ_χ N(T,χ) ≤ Σ_χ Σ_ρ W̃_in(ρ)" (lines 2229-2231) holds without GRH. Both displayed bounds are proved by the paper under form (1) only.

The Lean fields assert the o(1) forms for all large prime q with no hypothesis on the zeros. Nothing in the paper proves this. It is also not a triviality one could supply: the unconditional per-character Riemann-von Mangoldt formula has error O(log(qT)) per character, i.e. O((q−2)L) over the family, which is not ≤ ε(q−2)T₀L for small ε; the o(TL) family average is exactly what the explicit formula gives, and only on the line. Counter-reading: a reader of Inputs.lean concludes that (7.4) and (7.5) are unconditional results of Section 6; the paper does not say so.

Consequences. (i) The record's claim "No field is stronger than what the paper proves" (Inputs.lean:23, PAPER1-M1.md) is false for these two fields. (ii) M2, which plans to discharge `tail` and `count_upper` from Section 6, cannot do so as they stand: the derivation needs GRH, which the fields do not provide and which this repository does not import. (iii) Satisfiability is not affected: GRH is a theorem (grh-lean), so both fields are true, and `theorem11_of_inputs` is not vacuous.

Fix (cost-free). Add the hypothesis form (1) to both fields, mirroring `simple_form`:

    tail : ∀ A T₀ : ℝ, 1 ≤ A → 0 < T₀ → ∀ ε > (0 : ℝ), ∃ Q₀ : ℕ,
      ∀ (q : ℕ) [NeZero q], q.Prime → Q₀ ≤ q → ZerosOnLineMod q → ∀ T : ℝ, InWindow A T₀ q T → ...
    count_upper : ... → Q₀ ≤ q → ZerosOnLineMod q → ∀ T : ℝ, InWindow A T₀ q T → ...

In `propConclusion_of_inputs` the term `hZ : ZerosOnLineMod q` (Assembly.lean:308) is already in scope before `hQ₃` and `hQ₄` are applied (lines 360, 370); pass it. Update the two docstrings ("under form (1), lines 2199-2202") and the record. The summability conjunct of `tail` is unconditional and may stay outside the hypothesis if preferred.

### 3b. The other fields: implied by the paper (with minor points)

* `weight_pos` (Lemma 2.3(a), line 256), `weight_le` (Lemma 2.3(c), line 262): hypotheses 0 < σ ≤ 1, T > 0 as in the lemma; `wR := Re w` on ℝ, where w is real. The Lean `w`, `Gauss`, `wtilde` are the paper's Definition 2.2 term by term (interval integral over [−T,T], continuous integrand). HOLDS.
* `mw_asymp` (Lemma 2.3(d), lines 264-265): the proof at lines 319-331 gives |𝔪(w) − T/π| ≤ (T/π)(c₂σ + σ/(√π T)), so an absolute C = max(c₂, 1/√π) works, which is what the ∃C-before-∀A,T₀ form asserts; the threshold Q₀(A,T₀) covers σ(q) ≤ 1 and admissibility (line 355). `mw` is a Bochner integral of `wR`, integrable by Lemma 2.3(b). HOLDS.
* `moments` (Theorem 7.2, lines 2070-2086): main terms, λ (Defs.lean:139-140 vs lines 2075-2076), (q−2), 𝔪(w), L², L³ all match; the relative error O(log(T+2)/L) + o(1) → 0 uniformly on the window (line 2246). S₁, S₂ (Defs.lean:169-178) are the paper's series with multiplicity, w̃(ρ), L'(ρ,χ) = `deriv (LFunction χ) ρ`, M as at lines 225-226, χ̄ = χ⁻¹ (values are roots of unity or 0). HOLDS. Minor point: the field places the hypotheses (forms (2), (3)) after `Q₀ ≤ q`, i.e. per modulus, whereas the theorem's text assumes them globally. The per-q form is what the proof delivers (Lemma 4.7's C_L(ε) depends only on ε, Theorem 4.8, Propositions 4.9-4.10 have constants in ε, P only), so it is justified; but the literal form "(∀ q ≥ Q₀, hyp q) → ..." would cost nothing, since `hG` supplies the hypotheses for every q. Optional.
* `simple_form` (Lemma 7.3, lines 2116-2118, 2127-2129): under form (1), S₁(χ) and S₂(χ) equal their simple-zero forms and the three simple-zero series are summable. The conjugation identity L'(1−ρ,χ̄)M(1−ρ,χ̄) = conj(L'(ρ,χ)M(ρ,χ)) at ρ = 1/2 + iγ holds for Mathlib's `LFunction χ⁻¹` (Schwarz reflection of the Dirichlet series, b(n) real), and L'(ρ) = 0 at a multiple zero. HOLDS. Minor point: stated for every real T (including T ≤ 0, where w is 0 or the negated weight), every θ (not only (0,1/2)) and every P (not only admissible); all true, but outside the paper's text. Suggest `0 < T` at least.
* `moments_summable` (lines 371-376): true as stated (Gaussian decay of w̃ in the strip, polynomial growth of L', zero density), also for T ≤ 0 and σ(q) > 1 at small q. Minor point: the field is NOT used by Assembly.lean (grep: no `H.moments_summable`); it is a dead hypothesis in the trust boundary. Either remove it or add the paper's range (0 < T). The summability that `moments` needs is implicit in `moments` itself (a non-summable `tsum` would be 0 and the field false).
* `tail`, `count_upper` weaker o(1) forms: given GRH, (7.4) implies `tail` (main term over (q−2)TL is ≤ (b'σ/π)(1 + (log(L^A+3)+8)/L)/T₀ → 0; the additive error over (q−2)T₀L is ≪ σ q^{1/(16ω²)} L/(q−2) → 0) and (7.5) implies `count_upper` (relative error → 0 uniformly on the window by lines 2244-2249; additive error ≪ (1 + 1/T₀) q^{1/(4ω²)} L/(q−2) → 0). The reductions in the docstrings are correct.

### 3c. Parameters, consistency, disguised conclusion

σ, ω, L, the weight, the mollifier, λ, C_s, P_θ are all defined concretely (Defs.lean) as in the paper; the only existentials are the constants c₂ and C, placed uniformly (outside the ∀ over σ, T, A, T₀). No field is the conclusion in disguise: `moments` + `simple_form` + Cauchy-Schwarz give a lower bound for Σ w(γ) over simple zeros, and `tail`, `count_upper` convert weights to counts; the arithmetic is proved. Joint satisfiability: all nine fields are true statements (two of them because GRH is true), so `Paper1Inputs` is inhabited and `theorem11_of_inputs` is not vacuous.

## 4. The algebraic core

* Lemma 7.5 at P_θ (Proportion.lean): `Ptheta` = −θx² + (1+θ)x (line 2156); ∫P_θ = 1/2 + θ/6, ∫P_θ'² = 1 + θ²/3, λ(θ,P_θ) = 𝒜² + 𝒟 and C_s = 1 − (1+θ)^{-3}; at θ = 1/2: 19/24, 57/64, 19/27 (lines 2160-2164, 2183-2184). Recomputed by hand: all agree. The maximality half of Lemma 7.5 is not formalized and is not used by the proof of Theorem 1.1 (line 2253 uses only the value at P_θ). λ ≥ 1/12 (line 2150) and the choice of θ (lines 2252-2258) match. HOLDS.
* Lemma 7.3 inequality / Corollary 7.4 (CauchySchwarz.lean, Assembly.lean): the weighted Cauchy-Schwarz over pairs (χ, ρ simple) is rendered in two stages (per character over the `tsum`, then over the finite set of characters), equivalent to the paper's single application. S₂(w) > 0 is derived in `endgame` from the moment bounds (λ ≥ 1/12). HOLDS.
* Lemma 4.1 (CharacterSums.lean:62-134): τ(χ̄) = `gaussSum χ⁻¹ ZMod.stdAddChar` with `stdAddChar a = e(a/q)`; k̄ = k⁻¹ in ZMod q; both identities and the case q | n match lines 753-767. Lemma 4.2 (lines 155-185) matches lines 769-776 with Int.ModEq hypotheses. Lemma 5.3 (lines 189-259) matches lines 1522-1534; the odd case drops q ∤ a (both sides vanish at a = 0), a harmless generalization. HOLDS.
* Proposition 4.16 (Residues.lean). The model: Q₁^{(i)}, Q₂^{(i)} are defined at lines 1282-1287 as iterated residues at 0 of finite sums of Laurent monomials times e^x e^{θw} (e^{θw'}), "with 1/(w+w') expanded in powers of w'/w". For such integrands the iterated residue is coefficient extraction, Res_{z=0} z^k e^{cz} = c^{−1−k}/(−1−k)!, which is what `resExp`/`expCoeff` encode; the six monomials of −(x+w')(w−x)² and the exponents x^{−5} w^{−n−2} w'^{n}, with (−1)^n, are transcribed correctly (checked each of the six lines of `H2res` against the expansion), and the truncation at n = i' is exact because the w'-residue of w'^{n−i'−1} e^{θw'} vanishes for n > i' (`H2res_eq_zero_of_lt`). This is the paper's own proof procedure (lines 1383-1393), so the model is faithful to the paper's definition. Proved: Q₁^{(0)} for every P (as P(1)/2 − θ∫P, which is the paper's value under P(1) = 1), Q₂^{(0)} at P_θ, and the two coefficient identities of lines 2095-2099 at P_θ. Not proved: Q₂^{(0)} for general P. Consumption: nothing in the chain to `Theorem11` uses Q₁, Q₂ (λ is defined by its formula, Defs.lean:139), so the residue model cannot affect the headline statement. HOLDS, with the general-P case recorded as open in the docstring (correctly).

## 5. Licensing and provenance (GRHStatements.lean:1-28, NOTICE)

Verified against the local clone of lsernau/grh-lean (HEAD 72fead102f663d5c7a407964a13dc0cf9d977207, Luke Sernau, 25 Nov 2026) and the extracted archive: the four `def` texts are byte-identical to `grh-compact/src/Statements.lean`, which is byte-identical to `grh/src/Statements.lean` and to the archive's `src/Statements.lean`; grh-lean's LICENSE is Apache 2.0 and its README says "Copyright 2026 Anthropic, PBC"; the five theorem names quoted in the file's comment exist in `grh-compact/src/Main.lean`. The header's statements of commit, file, modifications (namespace, comments) and elaboration at our pin are accurate.

Minor points.
* grh-lean's own `grh-compact/NOTICE` says: "src/Statements.lean and the names and types of the five theorems in src/Main.lean are taken from that proof [Levent Alpöge's] unchanged". Our header says "Copyright 2026 Anthropic, PBC" and "nothing is copied from the archive"; the upstream NOTICE says the file we copied IS the archive's text, taken unchanged. The honest description is: the text originates in Alpöge's (unlicensed) archive and reaches us through grh-lean's Apache-2.0 distribution, whose NOTICE attributes it to Alpöge. The current wording could be read as asserting that Anthropic authored the four definitions.
* Apache 2.0 §4(d) asks a derivative work to carry the attribution notices of the upstream NOTICE that pertain to the copied part. Our root NOTICE reproduces Zeta23's NOTICE "in relevant part" but reproduces nothing of grh-lean's NOTICE. Fix: add to the grh-lean paragraph of NOTICE the two upstream sentences ("This product is a rewriting of Levent Alpöge's Lean proof ... src/Statements.lean ... taken from that proof unchanged"), and change the header's "nothing is copied from the archive" to a sentence that names Alpöge as the origin of the text and grh-lean as the licensed source. The WORKLOG entry of 16:11 ("Apache 2.0, Anthropic PBC") should carry the same attribution.
* The header calls the development "Alpöge's" and the record calls the theorem cited in Remark 9.1 `LFunction_eq_zero_re`; both agree with the paper's bibliography (`LeanRelease`, "[L. Alpöge] (attributed in LeanStatement)"). Consistent.

## Summary of required changes

1. Inputs.lean:116-119 and 127-129: add `ZerosOnLineMod q →` to `tail` and `count_upper`; thread `hZ` in Assembly.lean:360, 370; correct the docstrings and PAPER1-M1.md ("Nothing is stronger than the paper proves" is false as the file stands; the M2 plan must say that discharging these two fields uses form (1)).
2. Optional: remove or restrict the unused `moments_summable`; add `0 < T` (and the paper's ranges of θ, P) to `simple_form`; state `moments`' hypotheses globally.
3. NOTICE and GRHStatements.lean header: reproduce grh-lean's attribution of `Statements.lean` to Alpöge; reword "nothing is copied from the archive".
