# Hostile statement review, group G: milestone M8 (PAPER1-M8.md)

Status. Reviewed at commit 01a2cb1 in the detached worktree
`/private/tmp/claude-501/-Users-pruzze-Dev-zeta-explorations/cccc8fef-d683-4dab-ab8c-84e4a374968f/scratchpad/fable/wt-review-g`
(read-only; `git status` clean after the review). Read in full: the record
`lean/ZetaGap/PAPER1-M8.md`; the five new files `ZetaGap/Paper1/M8Core.lean`,
`M8Dirichlet.lean`, `M8Lindelof.lean`, `M8Zeta.lean`, `M8Final.lean`; the two
hypothesis structures they discharge, `ZetaGap/Paper1/ZetaRH.lean`
(`ZetaRHBounds`) and `ZetaGap/Paper1/S4Lindelof.lean` (`LindelofBounds`,
`lemLindelof`); `Statement.lean` (`Theorem11`, `Theorem11Conclusion`),
`GRHStatements.lean` (`DirichletLZerosOnLine`), `GRHBridge.lean`
(`RiemannHypothesisStrip`, `riemannHypothesisStrip_of_grh`,
`riemannZeta_ne_zero_of_half_lt_re`), the consumer `theorem11_of_RHbounds` and
`momentsInput_of_RHbounds` in `M7Final.lean`, and the statements of the
unconditional inputs `LFunction_eq_head_add_tail_lp`, `norm_sum_tailCoef_le_lp`
(S5LPartial.lean), `Zeta23.RvM.norm_riemannZeta_le_of_re_pos`
(Upstream/RvM/ZetaGrowth.lean), `zetaReg`, `zetaReg_one`, `zetaReg_of_ne`,
`differentiable_zetaReg` (S4Dnu.lean), and the M8 import block of the umbrella
`ZetaGap/Paper1.lean` (lines 244-250, 447-451). Paper: `after-grh/paper1-arxiv/cgg-family-arxiv.tex`,
Theorem 1.1 (lines 73-82), the three forms of the hypothesis (88-94), Lemma
lem:lindelof with proof (932-953), Lemma lem:zetaRH with proof (1082-1099), the
Theorem 7.2 (thm:moments) assembly (2070-2113), Remark 9.1 (2408-2420), and the
citation sites of the two lemmas (1027, 1129-1131, 1328, 1343, 1602). Run: a
scratch file `review-scratch-G/checkG.lean` (outside the worktree) with
`lake env lean` from `lean/ZetaGap` against the pre-built `.lake` (24 s, no
errors, no warnings): `#print axioms` on 16 theorems (the twelve of the record's
statement table where they are theorems, the three Core lemmas, the two vendored
or M5e inputs), `#print` of the seven definitions and structures involved and of
Mathlib's `RiemannHypothesis`, `set_option pp.parens true` on nine statements,
three consumer tests composing `theorem11_M8`, a test that the per-clause
nonvanishing hypothesis of `LindelofBounds` follows from `DirichletLZerosOnLine`
for every non-principal character (imprimitive included), and a consumer test
of `lindelof_core_M8` using its quantifier order. Greps for
`sorry|admit|native_decide|^axiom` over the five files and the umbrella: no
output (exit 1). No file named `*HOSTILE*` for M8 exists in the tree; none was
read, and no other review of M8 was looked for.

## Verdicts

| # | Item | Verdict |
| --- | --- | --- |
| 1 | `exists_log_ball_M8` (M8Core 37-40) | HOLDS |
| 2 | `borelCaratheodory_ball_M8` (M8Core 77-80) | HOLDS |
| 3 | `threeCircles_M8` (M8Core 107-112) | HOLDS |
| 4 | `lindelof_core_M8` (M8Core 208-215) | HOLDS |
| 5 | `dirS_M8`, `LFunction_dirS_bounds_M8` (M8Dirichlet 21, 54-56) | HOLDS |
| 6 | `norm_LFunction_le_poly_M8` (M8Dirichlet 82-83) | HOLDS |
| 7 | `lindelofBounds_holds : LindelofBounds` (M8Lindelof 98) and the truth and non-vacuity of `LindelofBounds` | HOLDS WITH MINOR POINTS |
| 8 | `zeta_pm_M8` (M8Zeta 101-105) | HOLDS |
| 9 | `zetaRHBounds_of_RHStrip_M8 : RiemannHypothesisStrip → ZetaRHBounds` (M8Zeta 365-392), with `deriv_bounds_M8`, `compact_bounds_M8`, `inv_bounded_low_M8`, and the truth of `ZetaRHBounds` under RH | HOLDS WITH MINOR POINTS |
| 10 | `zetaRHBounds_of_GRH : DirichletLZerosOnLine → ZetaRHBounds` (M8Zeta 398-399) | HOLDS |
| 11 | `zetaRHBounds_of_riemannHypothesis_M8` and `riemannHypothesisStrip_of_riemannHypothesis_M8` (M8Zeta 42-51, 402-403) | HOLDS |
| 12 | `theorem11_M8 : Theorem11` (M8Final 18-19) | HOLDS |
| 13 | `momentsInput_of_GRH_M8` (M8Final 22-23) | HOLDS |
| 14 | The record's five declared deviations | HOLDS |
| 15 | The record's claims ("no paper error", line numbers, axioms, counts, remark on headers) | HOLDS WITH MINOR POINTS |

No FAIL. No rule violation found. The minor points are documentation only and
are collected under "Documentation points".

## 1. `exists_log_ball_M8`

Statement (pp.parens): for f holomorphic on `ball c R`, zero-free there, R > 0,
there is F with `DifferentiableOn ℂ F (ball c R)`, `F c = log (f c)` and
`∀ z ∈ ball c R, cexp (F z) = f z`. This is a holomorphic logarithm of f on the
open disc, normalised at the centre by the principal branch. Junk: `Complex.log`
is applied only to `f c`, and `f c ≠ 0` is among the hypotheses (c is in the
ball since R > 0), so `log (f c)` is a genuine logarithm (`exp_log` applies).
Nothing downstream uses a branch property: M8Core line 243-245 derives
`(F w).re = Real.log ‖f w‖` from `exp (F w) = f w` alone, and line 256-257 uses
only `‖Log (f c)‖ ≤ |log ‖f c‖| + π` (`norm_log_le_M8`, which uses
`abs_arg_le_pi`, true for every w including w = 0). Point 4 of the record's
list for the review is confirmed. Axioms: standard three.

## 2. `borelCaratheodory_ball_M8`

Statement: M > 0, F holomorphic on `ball c R`, Re F ≤ M on the ball, 0 ≤ r < R,
‖z − c‖ ≤ r imply `‖F z‖ ≤ 2Mr/(R−r) + ‖F c‖(R+r)/(R−r)`. This is the classical
Borel–Carathéodory inequality (Titchmarsh 5.5, the form used in 14.2) centred at
c. R − r > 0 so the divisions are genuine. The hypothesis "Re F ≤ M on the open
ball" is weaker than Titchmarsh's "on the closed disc of radius R" and the
conclusion is on the closed disc of radius r < R, which is what the consumer
(item 4) needs. Axioms standard.

## 3. `threeCircles_M8`

Statement: 0 < r1 < r3 < R, F holomorphic on `ball c R`, ‖F‖ ≤ M1 on
‖z−c‖ ≤ r1, ‖F‖ ≤ M3 on ‖z−c‖ ≤ r3, r1 ≤ ‖z−c‖ ≤ r3 imply
`‖F z‖ ≤ M1^(1−θ) · M3^θ` with `θ = (log ‖z−c‖ − log r1)/(log r3 − log r1)`
(parenthesisation checked: the exponent of M1 is `1 − ((log‖z−c‖ − log r1)/(log r3 − log r1))`).
This is Hadamard's three-circles theorem in its standard interpolation form,
with the bound on the full annulus rather than only on the middle circle (which
is the same statement, since the middle circle is arbitrary). The log of
‖z − c‖ is genuine since ‖z − c‖ ≥ r1 > 0 and log r3 − log r1 > 0. The
hypotheses are stated on closed discs, matching the sup bounds on circles by the
maximum principle; the Lean statement is at least as strong as the textbook
form on the paper's domain (one application, item 4). Degenerate M1 ≤ 0: the
hypothesis is then unsatisfiable or forces F = 0 on the inner disc; irrelevant to
the consumer, which supplies M1 > 0. Axioms standard.

## 4. `lindelof_core_M8`

Statement (pp.parens, from the scratch run):

```
∀ {ε η B : ℝ}, 0 < ε → ε ≤ 1 → 0 < η → 0 < B →
  ∃ C, ∀ (f : ℂ → ℂ) (c : ℂ) (A : ℝ), 0 < A →
    DifferentiableOn ℂ f (ball c (3/2 − ε/4)) →
    (∀ z ∈ ball c (3/2 − ε/4), f z ≠ 0) →
    (∀ z ∈ ball c (3/2 − ε/4), ‖f z‖ ≤ exp A) →
    (∀ z ∈ ball c (3/4), ‖f z‖ ≤ exp B) →
    exp (−B) ≤ ‖f c‖ →
    ∀ z, ‖z − c‖ ≤ 3/2 − ε → |Real.log ‖f z‖| ≤ η·A + C
```

Quantifier order: `∃ C` precedes `∀ f c A`, so C depends on (ε, η, B) only, not
on the function, the centre or the growth exponent A. This is exactly the
uniformity that the two consumers need (A carries the dependence on K and t in
item 7, on ε and t in item 8), and it is the content of "uniformly in K" at
paper line 945-946. Junk: `Real.log ‖f z‖` is evaluated only at z with
‖z − c‖ ≤ 3/2 − ε < 3/2 − ε/4, hence inside the ball where f z ≠ 0, so ‖f z‖ > 0
and the logarithm is genuine. Hypotheses are satisfiable: the scratch consumer
test (section 6 of checkG.lean) instantiates the statement and derives
‖f z‖ ≤ exp(ηA + C) from it, and both M8Lindelof (line 145) and M8Zeta (line 171)
instantiate it with concrete data. This item corresponds to the heart of
Titchmarsh §14.2 (Borel–Carathéodory, then three circles), which is what the
paper cites at 944-947 and 1094; the Lean form is an abstraction with the
specific radii of Deviation 3. Point 2 of the record's review list confirmed.
Axioms standard.

## 5. `dirS_M8` and `LFunction_dirS_bounds_M8`

`dirS_M8 := ∑' n, ‖LSeries.term (fun _ => 1) (5/4) n‖` is a tsum of a family
proved summable (`summable_dirS_M8`, by `LSeriesSummable_of_le_const_mul_rpow`
at Re s = 5/4 > 1), so it is the genuine Σ n^{−5/4} and not the junk value 0;
`one_le_dirS_M8 : 1 ≤ dirS_M8` (checked in scratch). `LFunction_dirS_bounds_M8`:
for any `N`, `[NeZero N]`, any χ mod N, Re s ≥ 5/4: `L(s,χ) ≠ 0 ∧ ‖L(s,χ)‖ ≤ S ∧ ‖L(s,χ)⁻¹‖ ≤ S`.
The nonvanishing conjunct makes the inverse bound genuine. The inverse is
obtained from Mathlib's `DirichletCharacter.LSeries.mul_mu_eq_one` (1/L as the
Dirichlet series of μχ), so no analytic continuation issue. Includes the
principal character and the character mod 1 (ζ), as used in items 8-9 via
`LFunction_modOne_eq`. This replaces the paper's `|log L(s,ψ)| ≤ log ζ(1+η)`
(line 947), see Deviation 2. Axioms standard.

## 6. `norm_LFunction_le_poly_M8`

Statement (pp.parens): χ ≠ 1, Re s > 0 imply `‖L(s,χ)‖ ≤ 1 + (‖s‖ · ((2·q)/Re s))`,
q coerced to ℝ. Division by Re s > 0 is genuine. This is partial summation with
N = 1 using `norm_sum_tailCoef_le_lp : ‖Σ_{k≤n} tailCoef‖ ≤ 2q` (the
Pólya–Vinogradov-free trivial bound; the paper line 949-950 uses
|Σ_{n≤u} ψ(n)| ≤ K). It is valid on all of Re s > 0, hence on the paper's
1/2 ≤ σ ≤ 4, and polynomial in q(|t|+3) as needed (Deviation 1). The
underlying head/tail formula `LFunction_eq_head_add_tail_lp` (M5e) is
unconditional and has standard axioms (checked). Axioms standard.

## 7. `lindelofBounds_holds : LindelofBounds`, and `LindelofBounds` itself

The committed structure (S4Lindelof.lean 55-60, `#print` reproduced in the
scratch output, with pp.parens) is: for every 0 < ε ≤ 1/16 there is C such that
for all K, `[NeZero K]`, ψ mod K with 2 ≤ K, ψ ≠ 1, and
`(∀ s, 1/2 < Re s → L(s,ψ) ≠ 0)`, for all s with Re s ≥ 1/2 + ε,
`‖L(s,ψ)‖ ≤ C·(K(|Im s|+3))^ε ∧ ‖L(s,ψ)⁻¹‖ ≤ C·(K(|Im s|+3))^ε`. Compared with
the paper's Lemma lem:lindelof, lines 932-942: "ψ non-principal modulo K ≥ 2"
= `ψ ≠ 1`, `2 ≤ K`; the hypothesis "L(s,ψ) ≠ 0 for Re s > 1/2" is the
per-clause hypothesis; X = K(|t|+3) with t = Im s; "C_L(ε), depending only on
ε" = the quantifier order ε, then ∃ C, then K, ψ, s. The first two bounds of
the lemma are exactly the two conjuncts. Statement fidelity of the structure
holds; the theorem proves it with no hypothesis.

Is the unconditional proof a symptom of vacuity (record's point 1)? No. The
per-clause hypothesis is satisfiable: the scratch test (section 5 of
checkG.lean) proves it from `DirichletLZerosOnLine` for every K, every ψ ≠ 1,
with no primitivity assumption (Re s < 1 by GRH, Re s ≥ 1 by Mathlib's
`LFunction_ne_zero_of_one_le_re`). So the consumers (Section 4.4, paper line
1027; in Lean the S4 nonprincipal files via `lemLindelof`) can supply it under
the paper's hypothesis, and the structure is genuinely usable. The conclusion is
the Lindelöf-type bound at σ = 1/2 + ε, not a triviality: at σ = 1/2 + ε the
trivial bound is of order K(|t|+3), not its ε-th power. The unconditional form is
correct because the paper's lemma itself carries the nonvanishing as a
hypothesis (line 933-934), and Titchmarsh's argument uses GRH only through that
nonvanishing; the proof follows this (holomorphic logarithm on discs inside
Re s > 1/2 + ε/4, M8Lindelof 145-146).

Uniformity in K (record's point 3): the constant is `dirS_M8 + exp(ε·log 6 + C0)`
with C0 from `lindelof_core_M8 (ε := ε) (η := ε) (B := log S + 1)` (M8Lindelof
101-105), fixed before `intro K _ ψ hK hψ hnz s hs` (line 106). K enters only
through A = log(1 + 4K(|t|+4)) ≤ log 6 + log X (line 149-153). Confirmed.

Junk: L(s,ψ) is entire for ψ ≠ 1, so no pole; the inverse is bounded only after
`hne : L(s,ψ) ≠ 0` (line 147); the real power has base X ≥ 6 (line 109-112).

Imprimitive ψ (Deviation 5): the structure quantifies over every ψ ≠ 1 modulo K,
not only primitive ones, and so does the proof; the paper's lemma is stated for
"a non-principal character modulo K", likewise not only primitive. No
reduction to the conductor is needed because the nonvanishing is assumed for ψ
itself and the two unconditional inputs (items 5, 6) hold for every character.
The remark in the S4Lindelof.lean header (lines 37-38) about Euler factors at
p | K is a remark on the truth of the structure that is now superseded by the
proof; documentation point D2.

Minor points: documentation only (D2, D5).

## 8. `zeta_pm_M8`

Statement (pp.parens): `RiemannHypothesisStrip →` for 0 < ε ≤ 1/16,
`∃ C, 0 ≤ C ∧ ∀ s, 1/2 + ε ≤ Re s → 3/2 ≤ |Im s| → ζ(s) ≠ 0 ∧ ‖ζ(s)‖ ≤ C(|Im s|+3)^ε ∧ ‖ζ(s)⁻¹‖ ≤ C(|Im s|+3)^ε`.
Against the paper's first clause (lines 1083-1085: σ ≥ 1/2 + ε, |t| ≥ 2,
|ζ(s)|^{±1} ≤ C(ε)(|t|+3)^ε): the Lean range |t| ≥ 3/2 is larger (Deviation 4),
the constant depends on ε only (C is chosen at line 115 before `intro s`), and
`ζ(s) ≠ 0` makes the inverse genuine. Junk `riemannZeta 1`: the point s has
|Im s| ≥ 3/2 so s ≠ 1; the disc B(2+it, 3/2 − ε/4) used in the proof has
|Im z| > ε/4 (line 136-143), hence excludes 1, and `differentiableAt_riemannZeta`
is applied only with `z ≠ 1` (line 147). The unconditional input
`Zeta23.RvM.norm_riemannZeta_le_of_re_pos : 0 < Re s → s ≠ 1 → ‖ζ(s)‖ ≤ 1/2 + 1/‖1−s‖ + ‖s‖/Re s`
has standard axioms (checked). Axioms standard.

## 9. `zetaRHBounds_of_RHStrip_M8`, the three field lemmas, and the truth of `ZetaRHBounds`

The structure is built `where` field by field (M8Zeta 365-392), so each field
has exactly the committed type (ZetaRH.lean 70-104; `#print ZetaRHBounds` in
the scratch output agrees with the file). The committed fields against the
paper's Lemma lem:zetaRH (1082-1091) were the subject of the M5b review; here
I checked that they are what the paper says, since a false field would make the
theorem impossible rather than vacuous, and found no discrepancy: `zeta_pm`
(1084-1085), `deriv_bounds` (1085-1087, j ≤ 3, exponent ε), `logDeriv_bound`
(1087-1088, exponent 2ε, with `ζ(s) ≠ 0` so the quotient is genuine),
`compact_bounds` (1088-1090, region 1/2+2ε ≤ σ ≤ 2, |t| ≤ 2, |s−1| ≥ 1/4, with
`ζ(s) ≠ 0`), `inv_bounded_low` (1090-1091, σ ≥ 1/2+ε, |t| ≤ 2, stated off s = 1
with `ζ(s) ≠ 0`; the paper's 1/ζ is holomorphic with value 0 at s = 1, so the
Lean clause is the paper's clause minus one point at which the paper's value is
0 — a consumer needing the value at 1 would have to say so, and none of the
paper's citation sites 1129-1131, 1328, 1343, 1602 evaluates 1/ζ at 1).

The truth of the structure under RH is now a theorem: `RiemannHypothesisStrip`
(zeros in 0 < Re s < 1 on the line) implies it. `RiemannHypothesisStrip` is the
paper's "Riemann hypothesis" in the form of line 93-94 and is satisfiable (it
is RH). So dependent theorems (all of Sections 4.5 and 5 in Lean) are not
vacuous.

Field proofs, statement-relevant points only. `deriv_bounds_M8` (217-220): the
disc of radius ε about s with |Im s| ≥ 2 has |Im z| ≥ 2 − ε ≥ 31/16 > 3/2, so it
lies in the range of item 8 — this is why Deviation 4 was needed, and it is
sound. `iteratedDeriv j riemannZeta s` and `iteratedDeriv j (fun z => ζ(z)⁻¹) s`
are the genuine derivatives: ζ is holomorphic on the closed disc (z ≠ 1 there,
`disc_bounds_M8` 193) and 1/ζ is holomorphic there because ζ ≠ 0 on it.
`compact_bounds_M8` (256-262): the compact set `compactRegion_M8 ε` =
{1/2+ε ≤ Re ≤ 3, |Im| ≤ 3, ‖z−1‖ ≥ 1/8} contains the closed ε-disc about every
point of the paper's region (hsub, 279-294: uses ε ≤ 1/16 so 1/4 − ε ≥ 1/8),
excludes 1, and ζ ≠ 0 on it by RH; the constant does not depend on s. The
quotient `deriv ζ s / ζ s` is bounded with `ζ s ≠ 0` proved (hmem0). `inv_bounded_low_M8`
(323-325): for Re s ≥ 5/4 the series bound; for 1/2+ε ≤ Re s ≤ 5/4, |Im s| ≤ 2,
s ≠ 1, the identity `(s−1)/zetaReg s = (ζ s)⁻¹` is proved under `s ≠ 1`
(358-360) with `zetaReg s = (s−1)ζ(s)` (`zetaReg_of_ne`), and `zetaReg` is
entire (`differentiable_zetaReg`) and zero-free on Re > 1/2 (zetaReg 1 = 1 by
`zetaReg_one`, elsewhere by RH); continuity on the compact set gives the bound.
The compact set here includes the point 1, at which (z−1)/zetaReg z = 0 — the
paper's value — and the bound is then transferred to (ζ s)⁻¹ only for s ≠ 1.
This is the paper's continuity argument (1097-1098) made exact; it is the one
place where M8 goes beyond the paper's sketch in a way worth recording (the
paper says "by continuity, since ζ has no zero with σ > 1/2" and does not
mention the pole; the Lean proof needs the regularisation to handle the pole).
Not an error of the paper: 1/ζ is holomorphic on the region, as the paper's
sentence presupposes.

Minor point: documentation only (D1: ZetaRH.lean header still says the step
RH ⇒ ZetaRHBounds "is not formalised").

## 10. `zetaRHBounds_of_GRH`

`DirichletLZerosOnLine → ZetaRHBounds`, via `riemannHypothesisStrip_of_grh`
(GRHBridge 76-81: the character mod 1, `LFunction_modOne_eq`). The paper's
hypothesis (Remark 9.1, 2408-2416: every N ≥ 1, every χ mod N, 0 < Re s < 1,
L(χ,s) = 0 ⇒ Re s = 1/2) includes N = 1, whose only character has L-function ζ
(Mathlib `LFunction_modOne_eq : LFunction χ = riemannZeta` for any χ mod 1,
checked), so RH for ζ in the strip is an instance. The definition
`DirichletLZerosOnLine` printed in the scratch run agrees with the paper's
wording and with grh-lean's copied text (GRHStatements.lean 52-54). Axioms
standard.

## 11. `zetaRHBounds_of_riemannHypothesis_M8` and the Mathlib bridge

Mathlib's `RiemannHypothesis` (printed): `∀ s, ζ s = 0 → (¬∃ n : ℕ, s = −2(n+1)) → s ≠ 1 → Re s = 1/2`.
`riemannHypothesisStrip_of_riemannHypothesis_M8` applies it to a zero with
0 < Re s < 1: a trivial zero has Re s = −2(n+1) ≤ −2 < 0 (line 46-50), and
s = 1 has Re s = 1, not < 1 (line 51). Record's point 6 confirmed: the two
exclusions are outside the open strip. Axioms standard. This theorem is not used
by `theorem11_M8`; it is a convenience for a capstone on grh-lean's
`riemannHypothesis`.

## 12. `theorem11_M8 : Theorem11`

`Theorem11` is the committed `DirichletLZerosOnLine → Theorem11Conclusion`
(Statement.lean 63; `#print` in the scratch run agrees, and
`#print Theorem11Conclusion` shows the committed body with the Theorem 1.1
quantifier order: A, T₀, ε, ∃ Q₀, q prime ≥ Q₀, T in the window, finiteness of
the zero sets and (19/27 − ε)·ΣN ≤ ΣN_s). The proof term is
`fun h => theorem11_of_RHbounds (zetaRHBounds_of_GRH h) lindelofBounds_holds h`
(M8Final 18-19), matching the record (point 7): the GRH hypothesis h is used
twice, once for ζ through the character mod 1 and once as the hypothesis of
`Theorem11` inside `theorem11_of_RHbounds`. Consumer tests in scratch:
`example (h : DirichletLZerosOnLine) : Theorem11Conclusion := theorem11_M8 h`
elaborates, as does the explicit composition. `#print axioms theorem11_M8`:
`[propext, Classical.choice, Quot.sound]`. The record's reading "GRH implies the
conclusion of Theorem 1.1, with no hypothesis structure" is correct. The
fidelity of `Theorem11Conclusion` to the paper's Theorem 1.1 (lines 73-82) is the
M1 group's item and was not re-reviewed beyond confirming the definition is the
committed one.

## 13. `momentsInput_of_GRH_M8`

`DirichletLZerosOnLine → MomentsInput`, the composition of the M7Final theorem
`momentsInput_of_RHbounds` with items 7 and 10. Type-correct by elaboration;
axioms standard. `MomentsInput` (M3c) is a Lean trust-boundary structure, not a
statement of the paper; its fidelity belongs to the M3c group.

## 14. The five declared deviations

1. Polynomial bound: the Lean bound 1 + ‖s‖·2K/Re s (item 6) replaces the
   paper's 10(K(|t|+1))^{1/2} on 1/2 ≤ σ ≤ 4 (line 948-950). On the disc
   B(2+it, 3/2 − ε/4) it gives ‖L‖ ≤ 1 + 4K(|t|+4) (M8Lindelof 127-141), so
   A = log(1 + 4K(|t|+4)) ≤ log 6 + log X, and the three-circles step with
   η = ε gives ε·A + C0 ≤ ε log 6 + C0 + ε log X. The weakening (a worse power
   of X in the input) is absorbed because η is free in item 4; the output
   exponent is exactly the paper's ε. No weaker than the paper. Confirmed.
2. The bound on σ ≥ 1 + η: the paper uses |log L| ≤ log ζ(1+η) (line 947),
   which presupposes the identification of the logarithm with the Dirichlet
   series. The Lean proof uses only ‖L‖ ≤ S on Re ≥ 5/4 (an upper bound for
   Re F on B(c, 3/4)) and ‖L(c)‖ ≥ 1/S, ‖Log L(c)‖ ≤ log S + 1 + π at the centre
   (M8Lindelof 56-79, M8Core 256-257), then Borel–Carathéodory on B(c, 3/4).
   This is a different, weaker input yielding the same kind of bound on the
   inner circle; it is a proof deviation, not a statement deviation. Confirmed.
3. Geometry: centre 2 + it, inner radius 1/2, outer radius 3/2 − ε/2,
   Borel–Carathéodory disc 3/2 − ε/4, points ‖s − c‖ ≤ 3/2 − ε, which covers
   1/2 + ε ≤ σ ≤ 2 at height t (`norm_sub_center_M8`, M8Lindelof 47-51 gives
   ‖s − c‖ ≤ 2 − σ ≤ 3/2 − ε); σ > 2 is covered by the series (σ ≥ 5/4 branch).
   The whole paper range σ ≥ 1/2 + ε is covered. Confirmed.
4. |t| ≥ 3/2 for `zeta_pm_M8`: stronger than the field (|t| ≥ 2), needed for
   the derivative clauses (item 9). Confirmed.
5. No reduction to primitive characters: see item 7. Confirmed; the paper's
   lemma is likewise stated for non-principal, not necessarily primitive, ψ.

## 15. The record's claims

- Line numbers: lem:lindelof `\begin{lemma}` at 932, `\end{proof}` at 953;
  lem:zetaRH 1082, `\end{proof}` 1099; the record's "proof 944-952" and
  "proof 1093-1098" denote the proof text. Theorem 1.1 at 73-82; Remark 9.1 at
  2408. Correct.
- "No paper error": I found none in the two lemmas or their proofs. The two
  lemmas are now theorems in Lean (one unconditional, one from RH in the strip
  form), which is the strongest confirmation available of the lemma statements
  as the paper gives them. The paper's intermediate constant "10(K(|t|+1))^{1/2}"
  (line 949) is not used by the Lean proof; a hand check shows it is attainable
  by partial summation with the cut at N = 4K(|t|+1) (head ≤ 2√N, tail ≤
  K(1+2|s|)N^{−1/2}, total ≤ 8.5·(K(|t|+1))^{1/2} for 1/2 ≤ σ ≤ 4, |s| ≤ |t|+4),
  so the sentence at 948-950 is true as written. The paper's "the discs used in
  that proof do not contain s = 1" (1095-1096) holds for the Lean discs as well
  (item 8).
- "The proof sketches ... went through as written, with the simplifications
  above": Deviation 2 is a replacement of one of the three inputs the paper
  names at 946-947, not a simplification of the same input; the record's
  deviation list states this accurately, the summary sentence is loose. D4.
- Axioms: all sixteen printed in my run are `[propext, Classical.choice, Quot.sound]`,
  including the vendored `Zeta23.RvM.norm_riemannZeta_le_of_re_pos` and M5e's
  `LFunction_eq_head_add_tail_lp`. The record's "33 public theorems" matches the
  count of `theorem` declarations in the five files (7 + 5 + 7 + 12 + 2).
- Greps: confirmed, no `sorry|admit|native_decide|^axiom` in the five files or
  the umbrella.
- The record's remark that the headers of ZetaRH.lean and S4Lindelof.lean "still
  say that the structures are NOT proved in this development" is partly stale
  against the commit: both headers now carry a pointer to M8 (ZetaRH.lean 20-21,
  S4Lindelof.lean 17-19), but ZetaRH.lean 28-31 still says "The step
  RH ⇒ ZetaRHBounds is Titchmarsh's theorem and is not formalised ... A
  capstone discharging ZetaRHBounds would have to prove Titchmarsh §14.2 from
  RiemannHypothesis", which now contradicts lines 20-21. D1.
- Statement table: each row agrees with the Lean statement as printed; the
  `zeta_pm_M8` row correctly shows `∃ C ≥ 0`, the `lindelof_core_M8` row the
  quantifier order.

## Documentation points

D1. ZetaRH.lean lines 28-31 ("not formalised", "a capstone ... would have to
prove Titchmarsh §14.2") and the structure docstring line 67-68 ("Not proved
here") are stale or ambiguous after M8; lines 20-21 already point to M8. The
paragraph at 28-31 should be rewritten to say the step is proved in M8Zeta.lean.

D2. S4Lindelof.lean lines 34-39 ("Truth of LindelofBounds ... for imprimitive ψ
the Euler factors at p | K contribute at most ...") describes a proof route not
taken; the pointer at 17-19 is correct. A one-line note that the M8 proof needs
no reduction to the conductor would prevent a reader from looking for it.

D3. M8Zeta.lean `inv_bounded_low_M8` docstring (320-322) could say explicitly
that the compact set includes s = 1 and that the bound is transferred to
(ζ s)⁻¹ only for s ≠ 1; the paper's sentence at 1097-1098 does not mention the
pole, and the regularisation is the one genuinely new ingredient relative to the
paper's sketch. Worth a sentence in the record's proof map as well.

D4. PAPER1-M8.md "Paper findings": "went through as written" should read "went
through with the replacement of the σ ≥ 1 + η input (Deviation 2)"; the
deviation list is already accurate.

D5. PAPER1-M8.md, remark on the headers: partly superseded at commit (pointers
exist); the stale paragraph is ZetaRH.lean 28-31 specifically.

D6. `zetaRHBounds_of_riemannHypothesis_M8` is not on the path of `theorem11_M8`;
the record's result list could mark it as auxiliary (for a capstone on
grh-lean's `riemannHypothesis`).

## What was not checked

- The statements of the Mathlib theorems used (`Complex.borelCaratheodory`,
  `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`,
  `DifferentiableOn.isExactOn_ball`, `DirichletCharacter.LSeries.mul_mu_eq_one`,
  `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`) were not read
  in Mathlib source; they enter only proofs, which are kernel-checked, and the
  Lean statements of items 1-3 were checked on their own terms.
- The fidelity of `Theorem11Conclusion`, `InWindow`, `N`, `Ns`, `nonprincipal`
  (M1, Defs.lean) and of `MomentsInput` (M3c) to the paper, and of
  `theorem11_of_RHbounds`'s chain (M7), beyond confirming that `Theorem11` is
  the committed definition and that the composition elaborates. These belong to
  other groups.
- The consumers of lem:zetaRH at paper lines 1129-1131, 1328, 1343, 1602 and of
  lem:lindelof at 1027 against the Lean consumers of the two structures (M5/M6
  groups); M8 does not change the structures, so this review's concern was only
  that the committed fields are true statements of the paper's lemmas, which
  they are.
- The build was not re-run (`lake build`); the pre-built `.lake` of the worktree
  was used by `lake env lean`, which imported `ZetaGap.Paper1.M8Final` without
  recompilation, so the oleans correspond to the sources at 01a2cb1.
- The hand check of the paper's constant 10 at line 949 (item 15) is my own
  arithmetic, not a Lean proof; nothing in the Lean development depends on it.
- No file named `*HOSTILE*` and no other review of M8 was read.
