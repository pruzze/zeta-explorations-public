# Assessment of N. Johns, "Simple zeros on the critical line for a weighted family of Dirichlet L-functions, from polylogarithmic to polynomial height"

15 November 2026. Source: github.com/nic410/dirichlet-critical-zeros at
commit `42c1fda` (8 October 2026; first commit and release v1.0.0 on
30 September 2026), doi:10.5281/zenodo.23070759. The paper is
`paper/main.pdf` there, 74 pages, sha256 `e68819fb…3614`; a copy is
`external-review/johns-dirichlet-critical-zeros-42c1fda.pdf` (third-party
manifest). Everything below was read in the paper's TeX source, the Lean
sources and the compiled environment, not in the README.

The work is AI-produced (Claude agents as authors and referees, one
review and one statement audit by an OpenAI model); its own documents
state that no human has checked the proofs line by line. It is not on
arXiv. It cites this project (`Pru26`, the 2.4.1 deposit) in its Table 1
and in §1.5, and its literature record tracks the Carleman note.

## 1. What is claimed

Family: primitive characters of conductor q ∈ [ηQ, Q] with weight
ω(q) = w(q/Q)·q/φ(q); the log-wide weights are w(u) = u⁻² on [η, 1]
(so ω = Q²/(qφ(q))) and a sin²-smoothed variant. Zeros are counted in
(T, 2T] with multiplicity, and the proportions are ratios of weighted
family totals. With F_C(α) = α on [0, 1], F_C(α) = C on (1, 2], and

    p(β; F) = 2 − inf { ∫f² + ∬ f(x) f(y) F(|x−y|) dx dy :
                        f ≥ 0 even, supp f ⊂ [−β/2, β/2], ∫f = 1 },

the statements are:

| | Statement | Proof status in the source |
|---|---|---|
| Thm 1.1 | for every ε there is η₀ with: for η ≤ η₀, liminf_Q inf_T N₀ˢ/N ≥ p(2; F₁) − ε ≥ 0.9322 − ε, (log Q)^{a₀} ≤ T ≤ (log Q)^{A₀}; distinct ≥ 0.9661 − ε | written proof and Lean |
| Thm 1.2 | the same with p(2; F_{1.2688}) ≥ 0.8859 by a second route | written proof |
| Thm 1.3 | fixed η, smooth weight: 0.9155 (η = 10⁻³), 0.9241 (η = 10⁻⁴) | written proof, interval-arithmetic certificates |
| Thm 1.4(a) | (log Q)^{a₀} ≤ T ≤ Q^{κ₁}: N₀ˢ/N ≥ p((2+κ)/(1+κ); F₁) − ε, T = Q^κ | written proof and Lean |
| Thm 1.4(b),(c), Cor 1.5 | other weights, classical large sieve only: 0.7382 for w = 1_{[η,1]}, 0.7224 for the dyadic family | written proof |

The constant 0.9322 is Sono's GRH constant for a different statistic and
is reached only as η → 0; nothing is asserted for an individual
L-function or for unweighted averages.

## 2. What we checked, and the results

**2.1 Independent rebuild.** A fresh clone at `42c1fda` on macOS 27,
Apple silicon (the source documents a fresh-checkout build on x86-64
Linux; every rebuild it records belongs to its own review process). Toolchain `leanprover/lean4:v4.33.0-rc2`;
Mathlib at `51e6992e`, the pin this repository's `lean/ZetaGap` also
uses, taken from our existing build of it; `zeta23` (anthropics/formal-math
at `fbdc36bb`) compiled from source, 117 modules; then the 185 modules of
the two libraries. `lake build`: 9001 jobs, exit 0, 12.5 minutes wall,
peak 9.2 GB (`build_summary.log`). Two source files are imported by no
library root and are not built (`Families/Phase1/A/Axioms.lean`,
`Families/Ported/Second/StatementCheck.lean`; both are print scripts).

**2.2 Axioms and types, by our own file.** `scripts/OurAudit.lean`,
written here without the project's scripts (`our_audit.log`):

    'Families.thmMain' depends on axioms: [propext, Classical.choice, Quot.sound]
    'Families.Hybrid.thmH' depends on axioms: [propext, Classical.choice, Quot.sound]

`Families.thmMain` has type `Families.thmMain_Statement` and
`Families.Hybrid.thmH` has type `Families.Hybrid.thmH_Statement`, with no
hypotheses; a corollary in the paper's ratio form is derived from
`thmMain` alone in the same file. The sources contain no `axiom`, no
`native_decide`, no `sorry`, no `unsafe`/`implemented_by`/`extern`, no
`debug.*` option and no metaprogramming outside `scripts/` (the only
`set_option`s are `maxHeartbeats` and a linter option).

**2.3 Kernel replay.** The toolchain's standalone checker (`leanchecker`)
re-checked every declaration of the 185 built modules of `Families` and
`FamiliesH` in the kernel, from the compiled files and with the imports
taken as given: exit 0, no diagnostics, 22 minutes (`leanchecker.log`,
`leanchecker_modules.txt`). The source project does not report this check.
It excludes a compiled environment that differs from what the kernel
accepted.

**2.4 Statement fidelity (our reading).** The compiled statement, printed
by `#print` in `our_audit.log` and identical to the project's pinned
`Statements.baseline.txt` (reproduced here byte for byte), was compared
with Theorem 1.1 as printed:

| Paper | Lean | Verdict |
|---|---|---|
| primitive χ mod q, q ≤ Q | `famSum`: Σ_{q=1}^{⌊Q⌋} ω(q) Σ_{χ ∈ primChars q}; `primChars` = Mathlib's `IsPrimitive` | same |
| ω(q) = w(q/Q) q/φ(q) | `Weight.omega W Q q = W.w (q/Q) * q / q.totient` | same |
| w = u⁻² 1_{[η,1]}, and the sin² variant | `wSharpFun`, `wSmoothFun` | same |
| zeros with T < γ ≤ 2T | `zerosI χ T = {ρ : L(ρ,χ) = 0 ∧ T < Im ρ ≤ 2T}`, `L` = Mathlib's `DirichletCharacter.LFunction`; trivial zeros are excluded by T > 0 | same |
| N_χ with multiplicity | `Nchi` = Σ over `zerosI` of `analyticOrderNatAt` | same |
| N₀ˢ: simple and β = 1/2 | `Ns0chi` = ncard {ρ ∈ zerosI, Re ρ = 1/2, mult = 1} | same |
| liminf_Q inf_T N₀ˢ/N ≥ p − ε | `ProportionsAtLeast`: ∀ε′ ∃Q₀ ∀Q ≥ Q₀ ∀T ∈ [log^{a₀}Q, log^{A₀}Q]: (p − ε′)·N ≤ N₀ˢ | same, in product form |
| ∀ε ∃η₀ ∀η ≤ η₀ | as printed; η₀ may depend on a₀, A₀, as in the paper ("Fix 0 < a₀ < A₀") | same |
| p(2; F₁) ≥ 0.932282 | second conjunct, `0.932282 ≤ pC 1`, with `pC` = 2 − sInf of `Qf (FC 1)` over the admissible class | same |

Degenerate readings were looked for and not found: `Qf` ≥ 0 on the
admissible class, so the `sInf` is a true infimum; the zero sets are
finite, so `ncard` and `finsum` are true counts; the denominator is
positive for large Q and admissible weights exist
(`scripts/NonVacuity.lean`, 17 theorems, recompiled here, each on the
three standard axioms). The product form makes the statement true when
N = 0, which the non-vacuity theorems exclude.

**2.5 The constants.** `scripts/pc_check.py`, written here without the
project's certificate scripts, finds a step function with 400 cells in
floating point and evaluates the quadratic form exactly in rational
arithmetic; each value is a proved lower bound for p(β; F_C)
(`pc_check_400.log`). All eleven published constants are reproduced to
the six printed decimals: 0.932282, 0.885912, 0.738253, 0.722418 at
β = 2 with C = 1, 1.2688, 4.175, 5.5657, and the κ-column 0.912574,
0.894985, 0.865673, 0.824355, 0.797213, 0.764149, 0.727484. Anchors
independent of the source: the flat profile at β = 2, C = 1 gives exactly
11/12, which is H₂(2) of Section 9 of our article, and p(1; F₁) is the
Montgomery–Taylor constant. For C ≥ 4 the minimisation is not convex on
the simplex and needs several starting points; this affects only how
sharp the bound is, not its validity.

**2.5a Two-sided enclosures for C = 1 (16 November 2026).**
*Correction, 16 November 07:54:* the upper bound at β = 2 is not new.
Sono (Bull. Aust. Math. Soc. 93 (2016), Theorem 1.1 and Remark 1.2(2))
has the exact value 0.93228262… of this extremal problem with a proof
of optimality, and the source cites it. What is not in Sono or in the
source is the exact value for 1 < β < 2; a closed form for every
β ∈ [1, 2] is in `extremal-note/` (verified by a hostile reader on
16 November, `extremal-note/REVIEW-1.md`), and it lies in each
enclosure below. The enclosures stand as computed.
The source
proves lower bounds for p(β; F₁) and reports the optimum numerically
("only the lower bound is used", its Remark 7.4). `scripts/pc_enclosure.py`
proves an upper bound as well. The quadratic form is positive
semidefinite on real h supported in an interval of length β: since
min(|u|, 1) = 1 − (1 − |u|)₊, Q(h) = ∫h² − ⟨h, Λ∗h⟩ + (∫h)² ≥ 0, the
triangle Λ having Fourier multiplier at most 1 (the computation of his
Remark 7.4 without the restriction ∫h = 0). With Aφ := φ + ∫φ − Λ∗φ
and m the essential infimum of Aφ on the support, Q(g − cφ) ≥ 0 for
admissible g gives inf Q ≥ m²/Q(φ), so

    2 − Q(φ)/(∫φ)²  ≤  p(β; F₁)  ≤  2 − m²/Q(φ)

for any φ ≥ 0 with m > 0. For φ continuous and piecewise linear with
integer node values, Q(φ) is computed exactly (Boole's rule on a
quartic per cell) and m is bounded below exactly ((Aφ)″ is linear on
each cell). Results at 1320 cells per unit length, decimals rounded
outward (`pc_enclosure_1320.log`):

| statement | β | lower | upper |
|---|---|---|---|
| Theorem 1.1 | 2 | 0.9322826239 | 0.9322827087 |
| Theorem 1.4, κ = 1/4 | 9/5 | 0.9125749972 | 0.9125751271 |
| κ = 1/2 | 5/3 | 0.8949856997 | 0.8949858311 |
| κ = 1 | 3/2 | 0.8656742546 | 0.8656743866 |
| κ = 2 | 4/3 | 0.8243560955 | 0.8243562263 |
| κ = 3 | 5/4 | 0.7972141529 | 0.7972142823 |
| κ = 5 | 7/6 | 0.7641500885 | 0.7641502158 |
| κ = 10 | 12/11 | 0.7274851286 | 0.7274852531 |
| (anchor) | 1 | 0.6725007036 | 0.6725008236 |

The anchor row contains the Montgomery–Taylor constant
0.67250070368, which is known in closed form and is not used. So the
constants of Theorem 1.1 and of the κ-column of Theorem 1.4 are
determined to seven decimals: within the extremal problem with the
majorant F₁, no choice of profile gives more than 0.9322827087 at
bandwidth 2, and an improvement has to come from the large-sieve
side. The upper bound does not assume f even. For C > 1 the form is
not known to be positive semidefinite (the source checks it
numerically up to C ≈ 1.6), and this argument gives nothing there.

Verified by a hostile Fable reader (16 November, 01:30): the argument
and each step of the exact computation correct; an independent
implementation from the definition agrees with Q as exact fractions
at seven (β, N); the flat profile gives exactly 11/12, 2/3 and 23/27;
the source's step-function values and table entries were reproduced
and lie below the enclosures. Its one finding: the first log printed
decimals rounded to nearest, so that several printed endpoints were
on the wrong side of the proved rationals; the script now rounds
outward with integer arithmetic, and the table above is the corrected
log.

**2.6 The project's own audit script** (`their_audit.log`): `AUDIT
PASSED`. On macOS its textual `native_decide` check does not run
(`grep -P` is unavailable in BSD grep) and the script still prints
`native_decide: none`; the authoritative check is the environment scan in
its `Audit.lean`, which ran, and our own grep in 2.2 found none.

**Conclusion of Section 2.** Theorem 1.1 and Theorem 1.4(a), as printed,
are theorems relative to the Lean kernel, Mathlib and `zeta23` at the
pinned revisions, on our reading of the statement correspondence. That
reading is independent of the source project's own audits (we know of no
other from outside it); it is still a reading.

## 3. What we did not check

- The written proofs of Theorems 1.2, 1.3, 1.4(b), 1.4(c) and Corollary
  1.5, and the interval-arithmetic certificates behind the fixed-η values
  0.9155 and 0.9241 (`ctplus_arb.py`, `rw_arb.py`). These are not covered
  by Lean. The natural-weight constants 0.7382 and 0.7224 are among them.
- Any step of the written proof of Theorem 1.1; the kernel check makes
  that unnecessary for truth, not for understanding.
- `zeta23` and Mathlib themselves (trusted base, compiled or taken at the
  pinned revisions).
- The priority and novelty claims of the paper's §1.3.
- The statement correspondence for Theorem 1.4(a) beyond the printed
  types (the κ-dependence through `kappaT` and `betaK` was read, not
  stress-tested).

## 4. The mechanism, against Sections 9–10 of our article

The certificate is the one of our Lemma 3.2 and Section 9: the rank–trace
inequality needs an upper bound for the weighted second moment, and with
a majorant F of the form factor the proportion is 2 − inf of the
quadratic functional above. Our H(λ) = 2 − 1/λ − λ/3 and
H₂(λ) = 1 − 1/(3λ²) are its values at the flat profile; the source
optimises f (11/12 → 0.9322 at support 2).

What Section 9 lacked is the majorant F ≤ min(α, 1) on (1, 2). Our route
asked for an asymptotic evaluation of the family second moment (the
hypothesis P(λ)), whose k = 1 block needs zero-free-strip input; that is
Theorem S and the obstruction analysis. The source obtains the upper
bound without evaluating anything, by three steps.

1. Flattening. Replace Λ by Λ − Λ_R, Λ_R(n) = Σ_{r ≤ R} μ(r)φ(r)⁻¹c_r(n),
   R ≤ N^{1−ε}/(QT) on the block n ≍ N. For primitive χ of conductor
   ≥ ηQ and |t| ≤ 3T the character sums of Λ_R are O(Q^{−A}) (period
   [q, r] ≤ N^{1−ε}/T, mean zero; Poisson), and the mean square of
   Λ − Λ_R at n = Q^α is at most (1 + o(1)) min(α, 1 + 2ε) log Q
   (Graham, Goldston). The diagonal therefore already has the plateau.
2. Time localisation to intervals of n/√T integers, so that only large
   sieve constants on intervals of length ≤ Q^{2−ε} enter.
3. A large sieve inequality with constant C → 1, not for the family
   form itself but for a positive semidefinite Toeplitz form that
   dominates it on Q-rough vectors (corrected 15 November, evening: the
   first wording here said "for the weighted primitive family", which
   the source denies in so many words: "Theorem 1.1 does not go through
   LS(C) with C → 1; it uses the structured substitute of §6.2"; found
   by the hostile verification of the 2.5 batch, audit-25/VERIFY-25.md,
   S1). On Q-rough vectors the family form is a Toeplitz form of a
   signed Farey measure; a positive majorant of it, defined on all
   vectors, has local density at most (1 + O(1/log(1/η))) times the
   mean when the weights are spread evenly over the scales of q
   (Propositions 6.21, 6.24, Lemma 6.22), and the flattened vector, which
   is not Q-rough, enters through that majorant after a swap. For the
   family form on all vectors the source proves the constant 1.2688 in
   the limit, which is its Theorem 1.2 (0.8859). With flat or dyadic weights the density
   near rationals of small denominator exceeds the mean by a constant
   factor (4π²/9 for w = 1_{[1/2,1]}, the source's §8.4), which is why the sharp constant needs
   the log-wide weights and why the natural-weight constants stop at
   0.72–0.74.

Step 1 is the device our obstruction analysis did not consider. The
analysis is not contradicted: its conclusion was confined to the route it
examined, and 2.4.8 says so ("along the route analysed there"; "the
conductor-averaged route … is not among the routes that analysis
examined"). Its practical message, that an unconditional completion needs
strip input, is superseded for the conductor-averaged family.

## 5. Consequences for this project

1. **Part II.** PLAN.md's target, "unconditionally ≥ 11/12 − ε of the
   family's low zeros simple and on the critical line", is reached and
   exceeded by the source in a weighted variant of the family (0.9322,
   kernel-checked). For the natural weights of the CLLR family the source
   gives 0.72–0.74 unconditionally (written proofs only), against Theorem
   S's conditional H₂(λ). Theorem S remains correct as a conditional
   statement and loses its purpose as a programme; the Part II split
   note, as planned, would be a conditional theorem in a family where an
   unconditional and stronger one is public. Section 9's sentence on
   AF26's Remark 7.2 ("at the price of the constant") is also overtaken:
   with log-wide weights there is no price in the limit.
2. **Part I.** Unchanged by the source: Theorem 1.1 concerns the
   characters modulo one prime, where the source proves nothing (its
   §8.3: one modulus has q harmonics and the barrier is at bandwidth 1).
   Part I's position is set by Hua–Yang; see `../hua-yang-companion-assessment.md`.
3. **The AF26-v2 items of PLAN-HUMAN** (correspondence about Remark 7.2;
   a hostile check of the 0.811 route) are moot as research questions:
   the source's §8.6 examines that remark and its Theorems 1.2 and 1.4
   settle what the route yields.
4. **NEXT-PAPER (symplectic family).** Not unblocked by the flattening
   device as far as we can see: the step that fails there is the large
   sieve for real characters, where the available inequality loses a
   factor (QN)^ε. Unverified remark, recorded for whoever reopens it.
5. **A remark on Theorem S and the claims of 6 October 2026.** OpenAI's
   release of that date claims a zero-free half-plane Re s > 7/8 for ζ
   and Dirichlet L-functions (reported as formalised; a second manuscript
   with 11/12 is the one specialists are reading; no specialist
   verification of the complete proof was reported as of 25 October).
   This is recorded from secondary sources only, not verified at source.
   If the 7/8 statement holds uniformly, ZFS(λ, δ, B) holds for
   λ ≤ 8/7 and Theorem S would give H₂(8/7) = 143/192 = 0.7448 in the
   CLLR family without hypothesis. That is the same range as the
   source's natural-weight constants and is not a reason to revive
   Part II.

## 6. Points worth sending to the author

The paper asks for independent verification and corrections (AI-use
statement; contact by e-mail, issues disabled). We have: the outside
rebuild on a second platform with `zeta23` from source; an independent
audit file and statement reading; the kernel replay; the eleven constants
by an independent exact evaluation; the `grep -P` defect of `audit.sh` on
macOS; the two unbuilt source files. No mathematical defect was found.
