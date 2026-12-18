# Hostile review: the top-level statement `theorem11_M8 : Theorem11`

Reviewer: Fable 5.1 (sealed, blind). Date: 2026-12-16, 23:43 CET.

**Status.** Worktree at commit 5ecc394 (Lean content identical to 01a2cb1),
`lean/ZetaGap/.lake` prebuilt; every scratch file below imports the project
oleans and elaborates with `lake env lean` (Lean v4.33.0-rc2 pin). Read in
full: `lean/ZetaGap/ZetaGap/Paper1/M8Final.lean`, `Statement.lean`,
`Defs.lean`, `GRHStatements.lean`, `GRHBridge.lean`; the paper
`after-grh/paper1-arxiv/cgg-family-arxiv.tex` lines 1-140 (abstract,
Section 1 definitions at lines 66-71, Theorem 1.1 at lines 73-82, the three
forms of the hypothesis at lines 88-94) and lines 2395-2430 (Remark 9.1 at
lines 2408-2424); Mathlib `NumberTheory/LSeries/DirichletContinuation.lean`
lines 118-180 (`LFunction_changeLevel`, `LFunctionTrivChar_eq_mul_riemannZeta`)
and `NumberTheory/DirichletCharacter/Basic.lean` lines 240-330 (conductor,
`primitiveCharacter`). Run: four scratch files in
`/private/tmp/claude-501/-Users-pruzze-Dev-zeta-explorations/cccc8fef-d683-4dab-ab8c-84e4a374968f/scratchpad/fable/review-scratch-TOP/`
(`Axioms.lean`, `Hypothesis.lean`, `Conclusion.lean`, `Family.lean`; 257 lines
in all). Nothing in the worktree or the main repository was modified. No proof
file was read: this review is about what the statement says, not how it is
proved.

## Verdicts

| # | Item | Verdict |
|---|------|---------|
| 1 | Definitions in the statement against Theorem 1.1 and Section 1 of the paper | HOLDS |
| 2 | The hypothesis `DirichletLZerosOnLine` is GRH, not a refutable junk statement | HOLDS |
| 3 | The conclusion `Theorem11Conclusion` is not trivially true | HOLDS |
| 4 | Quantifier order and dependence of constants (A, T_0, the o(1)) | HOLDS |
| 5 | `#print axioms theorem11_M8` | HOLDS |
| 6 | (Note, not a verdict) Dischargeability by an external Lean proof of GRH | plausible; one bridging lemma identified and proved in scratch |

Overall: the statement means what Theorem 1.1 of the paper says and is not
empty. All points below the table marked "documentation" are taste, not rule
violations; no rule violation was found.

## 1. Definitions against the paper

`#print` output (Axioms.lean) of every constant the top statement unfolds to:

```
Theorem11 := DirichletLZerosOnLine → Theorem11Conclusion
Theorem11Conclusion :=
  ∀ (A T₀ : ℝ), 1 ≤ A → 0 < T₀ → ∀ ε > 0, ∃ Q₀,
    ∀ (q : ℕ) [NeZero q], Nat.Prime q → Q₀ ≤ q → ∀ (T : ℝ), InWindow A T₀ q T →
      (∀ χ ∈ nonprincipal q, (zerosUpTo χ T).Finite) ∧
      (19 / 27 - ε) * ∑ χ ∈ nonprincipal q, ↑(N χ T) ≤ ∑ χ ∈ nonprincipal q, ↑(Ns χ T)
InWindow A T₀ q T := T₀ ≤ T ∧ T ≤ Real.log ↑q ^ A           -- rpow, checked by rfl
IsZero χ ρ        := LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1
zerosUpTo χ T     := {ρ | IsZero χ ρ ∧ |ρ.im| ≤ T}
mult χ ρ          := analyticOrderNatAt (LFunction χ) ρ
N χ T             := ∑ᶠ ρ ∈ zerosUpTo χ T, mult χ ρ
simpleZerosUpTo   := {ρ | ρ ∈ zerosUpTo χ T ∧ mult χ ρ = 1}
Ns χ T            := (simpleZerosUpTo χ T).ncard
nonprincipal q    := {χ | χ ≠ 1}   (Finset.univ.filter)
```

Clause by clause against the paper:

- Paper lines 66-71: "Let q ≥ 3 be a prime ... χ runs over the q − 2
  non-principal characters modulo q, all of which are primitive. For T > 0 let
  N(T,χ) be the number of zeros ρ = β+iγ of L(s,χ) with 0 < β < 1 and |γ| ≤ T,
  counted with multiplicity, and N_s(T,χ) the number of those that are simple."
  - Strip 0 < β < 1: `IsZero`, identical (open strip; trivial zeros at Re s ≤ 0
    and the Euler-factor zeros on Re s = 0 are excluded on both sides).
  - Range |γ| ≤ T, symmetric, closed: `|ρ.im| ≤ T` (Family.lean, `Iff.rfl`).
    Not 0 < γ ≤ T; matches the paper and the abstract ("ordinate in [−T,T]").
  - Counted with multiplicity: `N` sums `mult`, the analytic order of
    `LFunction χ` at ρ. For χ ≠ 1 Mathlib's `LFunction χ` is entire and not
    identically zero, so the order is a positive natural (repo theorem
    `one_le_mult_of_isZero`); `mult χ ρ = 1 ↔ analyticOrderAt (LFunction χ) ρ = 1`
    (Conclusion.lean). "Simple" = analytic order 1 is the standard meaning.
  - "Simple" counted once each: `Ns` is the cardinality of the simple zeros.
    `Ns ≤ N` (repo theorem `Ns_le_N`), and `Ns = N` exactly when every zero up
    to T is simple (Conclusion.lean, proved).
  - Family: `nonprincipal q` is "χ ≠ 1" where `1 : DirichletCharacter ℂ q` is
    1 on units and 0 on non-units (Family.lean, `MulChar.one_apply`,
    `MulChar.map_nonunit`), i.e. the principal character. For q prime every
    χ ≠ 1 is primitive (Family.lean, via `conductor_dvd_level` and
    `eq_one_iff_conductor_eq_one`), so the Lean family and the paper's family
    coincide; `card_nonprincipal` (repo) gives q − 2.
  - L(s,χ): Mathlib's `DirichletCharacter.LFunction`, which equals the
    Dirichlet series for Re s > 1 (`LFunction_eq_LSeries`, Family.lean) and is
    the analytic continuation (Mathlib `differentiable_LFunction`); this is
    what Remark 9.1 (lines 2408-2424) says the paper means.
- Paper lines 73-82 (Theorem 1.1): "Fix A ≥ 1 and T_0 > 0" = `1 ≤ A → 0 < T₀`;
  "as q → ∞ through the primes" = `∀ q, Nat.Prime q → Q₀ ≤ q`; "uniformly for
  T_0 ≤ T ≤ (log q)^A" = `∀ T, InWindow A T₀ q T` with `Real.log` the natural
  logarithm and `^` the real power (checked `rfl` against `Real.rpow`);
  the inequality is stated in ℝ with the counts cast from ℕ, in the
  multiplicative form (19/27 − ε)·ΣN ≤ ΣN_s, no division.
- The first conjunct (finiteness of each zero set) is not in the paper. It is
  strictly additional, proved unconditionally in the repo (`zerosUpTo_finite`),
  and only makes the Lean statement stronger. Harmless.

Verdict: HOLDS.

## 2. The hypothesis is GRH and is not refutable

```
DirichletLZerosOnLine :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → LFunction χ s = 0 → s.re = 1 / 2
```

This is literally the sentence "every zero of every Dirichlet L-function
(analytically continued, every modulus N ≥ 1, every character including the
imprimitive and the principal ones) in the open critical strip lies on
Re s = 1/2". Scratch `plain_iff` (Hypothesis.lean) shows it is identical, up
to the order of the hypotheses, to the statement one would write on top of
Mathlib as "plain GRH". So the request "prove that `DirichletLZerosOnLine`
follows from a plain statement of GRH" has a one-line answer: it is that
statement.

The hostile question is whether it asks MORE than GRH as mathematicians state
it (GRH for primitive characters, RH included as the character mod 1), since
the extra content could be false on a Mathlib junk value. Checked:

- Junk at s = 1 (`riemannZeta 1`, `LFunction 1 1` for the principal
  character): Re s = 1 is excluded by `s.re < 1` (Hypothesis.lean:
  `¬ ((1 : ℂ).re < 1)` by `simp`). The hypothesis says nothing at the pole.
- Trivial zeros −2n−2 (even χ, ζ) and −2n−1 (odd χ): Re s ≤ 0, excluded by
  `0 < s.re` (Hypothesis.lean, two `example`s, proved).
- Euler-factor zeros of imprimitive characters. For χ mod N induced from the
  primitive ψ mod conductor(χ), Mathlib's `LFunction_changeLevel` gives
  L(s,χ) = L(s,ψ)·∏_{p | N} (1 − ψ(p) p^{−s}) for s ≠ 1. Each factor is
  non-zero for Re s > 0 because |ψ(p)| ≤ 1 and |p^{−s}| = p^{−Re s} < 1 for
  p ≥ 2 (scratch `euler_factor_ne_zero`, proved). Hence the Euler-factor zeros
  lie on Re s = 0 exactly, outside the open strip. (Side remark: for p = 1 the
  factor 1 − ψ(1)·1 is 0, scratch `example`; `Nat.primeFactors` excludes
  p = 1, so this never enters.)
- Principal character mod N > 1: `LFunctionTrivChar_eq_mul_riemannZeta` plus
  the Euler-factor lemma gives: a zero in the strip of L(s,χ₀) is a zero of
  ζ (scratch `example`, proved). So the hypothesis for χ₀ is RH, nothing more.
- N = 0: excluded by `[NeZero N]`.
- N = 1: `LFunction χ = riemannZeta` (`LFunction_modOne_eq`), so the
  hypothesis contains RH in the strip; the repo's `riemannHypothesisStrip_of_grh`
  (GRHBridge.lean:76) is this instance. RH is part of GRH as mathematicians
  state it.

Put together, scratch theorem (Hypothesis.lean, axioms
`[propext, Classical.choice, Quot.sound]`):

```lean
theorem dirichletLZerosOnLine_of_primitive (h : PrimitiveDirichletLZerosOnLine) :
    DirichletLZerosOnLine
theorem dirichletLZerosOnLine_iff_primitive :
    DirichletLZerosOnLine ↔ PrimitiveDirichletLZerosOnLine
```

where `PrimitiveDirichletLZerosOnLine` (GRHStatements.lean:56) is GRH for
primitive characters only. So the hypothesis is exactly GRH for primitive
characters (with the character mod 1, i.e. RH, included), and asks nothing
beyond it. It cannot be refuted from Mathlib without refuting GRH itself.
The repo's `GRHBridge.lean` does not contain this equivalence; see
documentation point D2.

Verdict: HOLDS.

## 3. The conclusion is not trivially true

Potential junk routes and the result of each (Conclusion.lean, all proved
unless stated):

- `Set.ncard` of an infinite set is 0: `Ns` is on the right-hand side of a
  `≤`, so a junk 0 could only make the inequality harder. In any case the sets
  are finite (`zerosUpTo_finite`, unconditional, in the repo; the simple zeros
  are a subset).
- `finsum` over infinite support is 0: `N` would then be 0 and the inequality
  trivial. The statement asserts finiteness as a conjunct, and
  `N_eq_sum` (repo) rewrites `N` as a `Finset.sum` over the finite zero set
  with every term ≥ 1 (`one_le_mult_of_isZero`). So `N χ T` is the honest
  count with multiplicity.
- Division by zero: there is none; the proportion is stated multiplicatively.
- Empty family: `nonprincipal 2 = ∅` (proved), so at q = 2 both sums are 0 and
  the inequality is 0 ≤ 0. This is the only prime with an empty family; for
  prime q ≥ 3 `(nonprincipal q).Nonempty` (proved). Since the conclusion is
  "for all primes q ≥ Q₀" and Q₀ is existential, the q = 2 case is irrelevant
  to the content, exactly as "q → ∞" is in the paper.
- Empty window: `InWindow A T₀ q T` is empty when (log q)^A < T₀, which happens
  for small q. Proved: for every A ≥ 1, T₀ > 0 there is Q₀ with the window
  nonempty (T = T₀ works) for all q ≥ Q₀. So the `∀ T` is not vacuous for the
  q that matter.
- Attempted junk proof of `Theorem11Conclusion` (scratch, `trace_state`
  output): after `intro`, `refine ⟨0, _⟩`, discharging the finiteness conjunct
  by `zerosUpTo_finite`, the remaining goal is

  ```
  ⊢ (19 / 27 - ε) * ∑ χ ∈ nonprincipal q, ↑(N χ T) ≤ ∑ χ ∈ nonprincipal q, ↑(Ns χ T)
  ```

  and `positivity`, `simp`, `norm_num`, `decide` all fail on it (the `first`
  combinator fell through to `sorry`, reported as "declaration uses sorry").
  There is no junk shortcut to the inequality: it is the paper's inequality
  about the actual zeros of the actual L-functions.

One more thing that was checked and is a non-issue: the statement does not
assert ΣN > 0 (so a hypothetical world with no zeros would satisfy it). The
paper's Theorem 1.1 does not assert it either; the asymptotic ΣN ~
(q−2)(T/π)log(qT/2πe) is a separate fact (used inside the proof, not part of
the theorem). This is faithful, not a gap.

Verdict: HOLDS.

## 4. Quantifier order and the dependence of constants

The paper (lines 74-81): fix A ≥ 1, T₀ > 0; as q → ∞ through the primes, the
inequality holds with 19/27 − o(1), uniformly for T₀ ≤ T ≤ (log q)^A; "the term
o(1) depends only on q, A and T₀".

The Lean order is `A, T₀, ε, ∃ Q₀, q, T`: Q₀ is chosen after A, T₀, ε and
before q and T. So Q₀ depends on (A, T₀, ε) only; in particular not on T
(uniformity in the window) and not on q. This is the ε–Q₀ form of "o(1) as
q → ∞, depending on A and T₀ only, uniform in T".

To make sure the ε-form is at least as strong as the paper's o(1)-form (and
not merely "for each T"), scratch theorem `o1_form` (Conclusion.lean, axioms
`[propext, Classical.choice, Quot.sound]`) proves from `Theorem11Conclusion`:

```lean
∀ A T₀, 1 ≤ A → 0 < T₀ →
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧
    ∀ (q : ℕ) [NeZero q], q.Prime → ∀ T, InWindow A T₀ q T →
      (19/27 - δ q) * ∑ χ ∈ nonprincipal q, (N χ T : ℝ) ≤ ∑ χ ∈ nonprincipal q, (Ns χ T : ℝ)
```

with δ built from A, T₀ only (δ q = inf of the admissible ε at q), i.e.
exactly "o(1) depending only on q, A, T₀" for every prime q and every T in
the window. The converse direction is immediate. There is no hidden
dependence: all the constants of the statement are the bound variables
listed above.

Verdict: HOLDS.

## 5. Axioms

```
'ZetaGap.Paper1.theorem11_M8' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.momentsInput_of_GRH_M8' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorryAx`, no additional axioms. The statement `Theorem11` itself is a
`def : Prop` with no proof term; `theorem11_M8` is the kernel-checked proof.

Verdict: HOLDS.

## 6. Dischargeability by an external Lean proof of GRH (note)

`Theorem11` is `DirichletLZerosOnLine → Theorem11Conclusion`, and
`DirichletLZerosOnLine` is stated purely in Mathlib vocabulary
(`DirichletCharacter.LFunction`, `Complex.re`), with no project-specific
constant. An external development proving GRH in the form "zeros of
`DirichletCharacter.LFunction` in the open strip have Re s = 1/2" can
discharge it as `theorem11_M8 h`.

Bridging needed:

- If the external theorem has the same shape as `DirichletLZerosOnLine`
  (GRHStatements.lean says the four defs are copied verbatim from grh-lean's
  `Statements.lean`, only wrapped in a namespace), the bridge is
  `theorem bridge : ZetaGap.Paper1.DirichletLZerosOnLine := <external theorem>`,
  which closes by delta-unfolding both defs. The practical obstacle is a common
  Mathlib pin: both projects must be built against one Mathlib so that
  `DirichletCharacter.LFunction` is one constant. This review did not fetch
  grh-lean and did not check the byte-identity claim.
- If the external development only provides the primitive-character form
  (`PrimitiveDirichletLZerosOnLine`), the bridging lemma is
  `dirichletLZerosOnLine_of_primitive` above (about 25 lines on Mathlib's
  `LFunction_changeLevel`, `changeLevel_primitiveCharacter`,
  `primitiveCharacter_isPrimitive`, `conductor_ne_zero`, `norm_le_one`,
  `norm_natCast_cpow_of_pos`). It is proved in scratch and axiom-clean.
- If it provides only the half-plane form (`DirichletLNonvanishingRightOfHalf`,
  non-vanishing for Re s > 1/2), the bridge needs the functional equation to
  reflect zeros with Re s < 1/2, as GRHBridge.lean:17-20 already notes.
  Mathlib has the functional equation for primitive characters
  (`DirichletCharacter.completedLFunction_one_sub` family); the work is
  routine but not present in the repo.

## Documentation points

All taste; none is a rule violation.

- D1. Remark 9.1 (paper line 2415-2417) says Mathlib's `LFunction` "is ζ(s)
  for N = 1 and s ≠ 1". Mathlib's `LFunction_modOne_eq` is an equality of
  functions, so it holds at s = 1 as well (both sides take Mathlib's value at
  the pole). The qualifier "s ≠ 1" is harmless but not needed; keep it only if
  the intent is to avoid speaking about the junk value at the pole, in which
  case "for s ≠ 1" reads as a restriction that is not there.
- D2. GRHBridge.lean derives the three forms used in the paper from
  `DirichletLZerosOnLine` and remarks on the half-plane form, but does not
  record that `PrimitiveDirichletLZerosOnLine` (which is what "GRH" means to a
  mathematician) is equivalent to `DirichletLZerosOnLine`. Since the hypothesis
  of a theorem is where a hostile reader looks for over-strength, adding
  `dirichletLZerosOnLine_of_primitive` (scratch Hypothesis.lean, axiom-clean)
  to GRHBridge.lean would document that the Lean hypothesis asks exactly GRH
  for primitive characters and nothing more. It also covers the capstone case
  where an external development delivers only the primitive form.
- D3. The docstring of `Theorem11Conclusion` (Statement.lean:23-44) could add
  one sentence that for q = 2 the family is empty and for small q the window
  may be empty, so that the statement has content only for large q, exactly as
  the paper's "q → ∞"; both facts were proved in scratch in a few lines each.
- D4. `nonprincipal` is defined as "χ ≠ 1" while the paper (line 67) also says
  "all of which are primitive". For prime q these agree (scratch Family.lean,
  6 lines); a one-line remark or lemma in Statement.lean would close the
  loop for a reader who checks the family against the paper.
- D5. The finiteness conjunct in `Theorem11Conclusion` is not part of the
  paper's statement. Its docstring explains why it is there (to make the
  `finsum` honest for a reader of the definition alone); this is a good
  reason, and it is already stated. Nothing to change; noted so that nobody
  mistakes it for a discrepancy.

## What was not checked

- The proofs: no file other than the five statement-level files was read, by
  design. That the proof of `theorem11_M8` is kernel-checked is taken from the
  axiom printout.
- grh-lean (or any external GRH development): not fetched; the claim in
  GRHStatements.lean that the four defs are byte-identical to grh-lean's
  `Statements.lean` was not verified, nor which theorems that development
  actually proves.
- Mathlib's definition of `DirichletCharacter.LFunction` beyond the three
  facts used (`LFunction_eq_LSeries` on Re s > 1, `LFunction_modOne_eq`,
  `LFunction_changeLevel`, `differentiable_LFunction`): it is taken from
  Mathlib as the analytic continuation of L(s,χ).
- Corollary 1.2 and Proposition 8.x (the 6/7 statement) of the paper: not
  part of `theorem11_M8`.
- Whether 19/27 is the right constant: a proof-level question.
- The byte content of `nonprincipal q` for composite q (irrelevant: the
  statement quantifies over primes).
