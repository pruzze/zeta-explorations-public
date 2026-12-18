# RH-LANDSCAPE — the territory around the Riemann Hypothesis

**Date: 24 Aug 2026.** Free-ranging but grounded ideation, commissioned by
Fredrik: *"Which other areas within/around RH are there to explore besides
what we are doing? Make a list of potential areas. Brainstorm freely."*

**What this project already does (excluded from the list):**
family-averaged critical-line proportions for Dirichlet L-functions at
polylog height (2/3; floor now (log q)^{1+ε} pending integration); the
height-axis map with the linear-D₀ wall (MAP.md); Part II's
strip-conditional Theorem S (ZFS ⟹ H₂(λ)) with the completed obstruction
analysis — unconditional 11/12 is quasi-RH-hard, one unexplored signed-
assembly route (R5); family pair-correlation numerics; Lean formalization
of the counting cores. **Adjacent, running tonight in parallel:** the
Zone D shell reconnaissance (zero-density deletion at intermediate
heights, the Hua–Yang §3 joint frontier). It is entry 0 below by
reference only — not duplicated here.

**The toolkit whose leverage each entry is scored against:**
1. AI long-shift exploration (parallel night shifts, cheap breadth);
2. the adversarial verification protocol (hostile Fable review before
   anything is believed — the project's core epistemic asset);
3. Lean formalization capacity (ZetaGap, 56+ theorems, vendored
   zeta-23-lean core);
4. numerics infrastructure (Dirichlet family sweeps, pair-correlation,
   certificate empirical checks, explicit-constants discipline);
5. the family/certificate machinery itself (Gevrey/Ingham/K-box window
   optimization, rank–trace certificates, the H5-ledger discipline of
   naming every constant and import).

**Honesty conventions.** Each entry carries a difficulty/risk call and,
where applicable, a **GRAVEYARD** flag: approaches with a long record of
attracting and consuming effort without output. A graveyard flag does not
mean "do not enter"; it means "enter only with a deliverable that is
valuable even if the big goal is untouched."

---

## 0. (Reference) Zone D shells — zero-density deletion at intermediate heights

Covered by tonight's parallel reconnaissance and PLAN.md §A+. The one
mechanism that can pass Wall 2, per the two-sided linear-D₀ theorem
(VERDICT-V2). Joint-frontier candidate with Hua–Yang (arXiv:2608.16034).
Not expanded here.

---

# A. Other families and transfers

## 1. The symplectic port: real primitive characters / quadratic twists

**What.** Rerun the entire Theorem-E machine over the family of real
primitive characters χ_d, fundamental discriminants |d| ≤ D (or the
prime-discriminant subfamily). This is the *symplectic* family in the
Katz–Sarnak classification, versus our current *unitary* family: the
1-level density has a different kernel, zeros repel the central point
differently, and the central value L(1/2, χ_d) is conjectured
non-negative (Chowla: nonzero). A "positive proportion on the line at
polylog height, d-averaged" theorem in this family would be a genuinely
different result, not a corollary.

**Our angle.** The counting cores (trace asymptotic, Gevrey windows, the
four-case structure of Lemma 4.4, the certificate arithmetic) were built
family-generically and then specialized; the port forces exactly one
genuinely new module — orthogonality. For real characters the exact
orthogonality over χ mod q is replaced by quadratic-reciprocity /
Poisson-summation character sums over d, i.e. Jutila-type bounds. The
long-shift protocol is well suited to mapping precisely which of the four
cases of Lemma 4.4 survive, which need Poisson main terms, and where the
Gauss-sum weight changes constants. Lean cores for the certificate side
transfer verbatim (the H₂ arithmetic is symmetry-type-agnostic up to the
kernel).

**Difficulty / state of the art.** Medium-hard; the off-diagonal is
harder than in the unitary family. Soundararajan's 87.5% non-vanishing at
the central point still stands; recent activity is lively (large central
values near 1/2, arXiv:2508.12205; extreme central values with prime
conductors, arXiv:2306.16886).

[CORRECTED 24 Aug after the landing survey, `the-landing.md` §1f: two
citations in the original version of this paragraph were wrong.
Conrey–Soundararajan is a **real-zero-freeness** result (a positive
proportion of χ_d have no real zero in a range — roughly 20%), NOT an
"all low zeros on the line" statement; and an implicit ~94% attribution
to Baluyot–Pratt conflated their work with **Özlük–Snyder's GRH-conditional
15/16**. Neither corrected statement weakens the entry — the survey
UPHELD its central claim and strengthened it: **no on-line window
proportion exists for the quadratic family at ANY height**, so the first
such result in a growing window would be first-in-family, not merely
first at polylog height. The survey also names the structural reason the
cell is empty, which doubles as the opportunity: there is no
unconditional asymptotic large sieve for quadratic characters
(Conrey–Rodgers need Lindelöf, length < 2), and everyone else's route
goes through the ALS.

**[FURTHER CORRECTED 25 Aug — the hopeful reading here was wrong.]**
This paragraph recorded that our machine sidesteps the ALS because its
prime side is orthogonality plus congruence counting. The dedicated
prime-side study (`symplectic/PRIME-SIDE.md`) refutes it: Paper 1's
ALS-free prime side is an artifact of the FIXED-MODULUS group
structure, not of the certificate architecture. Real characters carry
χ_d(mn), so the effective modulus is X² and the machine's reach stops
at λ = 1/2, while the certificate turns positive only at
λ > 3 − √6 ≈ 0.5505. The gap needs ALS-grade input for real characters,
and Heath-Brown's ε-loss is fatal at polylog budget. The cell is empty
because the wall is real for everyone, us included. What remains: an
unconditional 5/12-distinct-zeros window statement at λ = 1/2 − ε
(still first-in-family), and 2/3 only under GRH. Attribution fix from
the same study: the relevant Poisson bound is Granville–Soundararajan
GAFA 2003 Lemma 4.1, not Jutila.]

**Night shift.** (a) Numerics: adapt dirichlet_family.py to χ_d,
compute the family 1-level density and pair correlation with the exact
theorem window at polylog height, confirm the symplectic kernel appears;
(b) theory: a feasibility memo listing the Lemma-4.4 case analysis under
Poisson summation — where the diagonal sits, what plays the role of the
m·r ≥ q−1 empty bottom. Deliverable: a go/no-go map like WALL1's.

## 2. Function fields — the laboratory where RH is a theorem

**What.** Over F_q[t], RH for curves and for Dirichlet L-functions of
polynomial moduli is Weil's theorem: all zeros are on the circle
|u| = q^{-1/2}. Every question we ask conditionally or partially in the
number-field family can be asked *unconditionally and exactly* there:
proportions, pair correlation (Katz–Sarnak equidistribution of Frobenii
gives GUE/USp limits as theorems), and — the interesting part for us —
the *method* questions: what does our window architecture, the linear-D₀
wall, and zero-density deletion look like in a world where the answer is
known? If the analog of Wall 2 stands in F_q[t] even though RH is true
there, the wall is a limitation of the architecture, not evidence about
zeros; if it falls there, the mechanism that fells it is a concrete
import candidate. Function fields have historically exported exactly
such mechanisms (e.g. the shift to spectral/cohomological thinking).

**Our angle.** This is cheap, decisive, and nobody does it for *this*
purpose: the literature uses function fields to verify statistics
conjectures (e.g. symplectic zero correlations, arXiv:2607.06022; Tao's
function-field zeta statistics notes), not to stress-test proof
architectures. Zeros are eigenvalue angles of unitarized Frobenius —
computable exactly by linear algebra over finite fields, no floating
point, no truncation. The certificate machinery becomes literally
checkable: a certificate either counts the angles or it does not. Lean
angle: finite, decidable objects — the most formalizable corner of the
whole subject.

**Difficulty / risk.** Low barrier to entry, medium risk that the analogy
is *too* clean (no archimedean place, no small primes — the very terms
that make our A5/A7 thresholds hurt are absent, so some walls may
trivialize for uninteresting reasons). That outcome is itself
informative: it localizes which wall premises are archimedean.

**Night shift.** Implement Dirichlet characters mod P(t) for small q and
deg P; compute L-polynomials exactly (they are polynomials of degree
deg P − 1); run the analog of the Beurling/linear-D₀ lower-bound argument
against them. One night suffices for a first verdict on "does Wall 2
exist over F_q[t]?".

## 3. GL(2): modular-form and Maass-form families at polylog height

**What.** The level- or weight-aspect analog of Theorem E for holomorphic
newforms (Petersson-weighted) or Maass forms (Kuznetsov-weighted):
proportion of low zeros of L(s, f) on the critical line, averaged over
the family. Critical-line proportions for individual GL(2) L-functions
are far weaker than for ζ; family-averaged low-lying zero results exist
(Iwaniec–Luo–Sarnak school) but a polylog-height *proportion* theorem
with certificate discipline does not.

**Our angle.** The architecture (window + trace + certificate) is
family-generic; the trace formula module swaps orthogonality for
Petersson/Kuznetsov, whose off-diagonal is Kloosterman sums — and the
project just built Weil-bound Kloosterman expertise (Proposition W1).
The same product-dyadic decomposition instinct applies.

**Difficulty / risk.** Hard. The Petersson off-diagonal is not a
perturbation; Bessel transforms replace our clean archimedean factors,
and the four-case anatomy of Lemma 4.4 will not survive intact. Risk of
a multi-week import project before the first honest lemma. State of the
art: ILS-type densities, Bui–Milinovich-type non-vanishing; no polylog
floor map exists.

**Night shift.** Scoping only: a WALL1-style feasibility memo — which
modules port, which imports (Petersson formula with explicit constants)
exist in citable explicit form, what the first provable statement would
be. No proving on night one.

# B. Criteria and equivalences

## 4. de Bruijn–Newman: push Λ ≤ 0.22 down

**What.** The de Bruijn–Newman constant Λ satisfies 0 ≤ Λ ≤ 0.22:
Rodgers–Tao proved Λ ≥ 0 (Forum of Math, Pi 2020), Polymath 15 proved
Λ ≤ 0.22 (Tao–et al., arXiv:1904.12438); RH is exactly Λ ≤ 0. The upper
bound is a *computation-limited* result: it combines effective bounds on
the heat-flow evolution of ξ with numerical RH verification up to a
finite height. Polymath 15's input height and their barrier certificates
are documented in an open repo (km-git-acc/dbn_upper_bound).

**Our angle.** This is the entry most shaped like what the project
already did once (the 67.2% result was "two papers no one had combined"
plus verified computation). The pipeline is public, the dependency of
the bound on verification height and on the barrier computation is
explicit, and Platt–Trudgian's 3·10^12 verification (arXiv:2004.09765)
post-dates parts of the Polymath tooling. Long-shift compute + hostile
verification + (stretch goal) Lean-certifying the barrier certificate
is a natural fit. An improved constant, even 0.22 → 0.2, is a citable
result with a named object.

**Difficulty / risk — honest.** The dependence on verification height is
*logarithmic*; Polymath 15 themselves noted diminishing returns, and the
binding constraint may be the barrier computation, not the height. A
night-one audit may conclude "no cheap win," and that must be an
acceptable outcome. Medium difficulty, well-posed, bounded downside
(the audit itself is knowledge).

**Night shift.** Clone dbn_upper_bound; extract the exact functional
dependence Λ(X_verified, barrier params); recompute what 3·10^12 (and
any newer height) buys; identify the true bottleneck. Deliverable: a
one-page "is 0.2 reachable?" verdict with the constants named.

## 5. Nyman–Beurling / Báez-Duarte: the approximation criterion

**What.** RH ⟺ the constant function 1 is in the closed span of
{ρ(θ/x) : 0 < θ ≤ 1} in L²(0,1) (Nyman–Beurling), and Báez-Duarte
(math/0202141) reduced this to integer dilates. The quantitative form:
the distance d_N of 1 from the span of the first N dilates should decay
like (2 + γ − log 4π)/log N (conjectured constant, Burnol); RH is
d_N → 0.

**Our angle.** Sharp numerics on d_N are a linear-algebra problem
(Gram matrices of known inner products) — ideal night-shift material;
and the criterion is a clean, self-contained *formalization target*
(the equivalence itself in Lean would be a first). The certificate
mindset applies: lower bounds on d_N are unconditional theorems.

**Difficulty / risk. GRAVEYARD (partial).** As a *proof route* NB/BD has
consumed serious effort for 25 years with no mechanism ever proposed for
actually driving d_N to 0 — the criterion repackages RH without
weakening it. Recent activity is structural (Hardy-space reformulations,
arXiv:2203.05030), not progress toward the bound. Enter only for the
numerics-plus-formalization deliverable, not for RH.

**Night shift.** Compute d_N to N ~ 10^5–10^6 with rigorous error
control; test Burnol's constant; publish the data. Alternatively: state
the Báez-Duarte criterion in Lean and prove the easy direction.

## 6. Li / Keiper–Li coefficients — family version

**What.** RH ⟺ λ_n ≥ 0 for all n (Li 1997), where λ_n are explicit
sums over zeros. Keiper's numerics and Voros's asymptotics say λ_n
grows tamely under RH and oscillates exponentially otherwise; the
first ~10^5 coefficients behave (computations through 2025 agree with
RH to the visible digits).

**Our angle.** The *family-averaged* Li coefficients for Dirichlet
L-functions — ⟨λ_n(χ)⟩ over χ mod q — appear essentially unstudied
numerically, and the GUE fluctuation predictions for λ_n (Lagarias)
have a family analog our pair-correlation infrastructure can test
directly. Low effort, genuine data novelty.

**Difficulty / risk. GRAVEYARD (as a proof route).** Positivity of all
λ_n is exactly RH; partial positivity results are equivalent to
zero-free regions already known. As data/conjecture-testing: easy and
safe, but the ceiling is "a nice numerical note."

**Night shift.** Compute λ_n(χ) for the family q ~ 10^3–10^5, n ≤ 100;
compare mean and variance to the ratios-conjecture prediction; one plot,
one table, one short memo.

# C. Spectral and positivity programs

## 7. Weil positivity at finite rank (Connes–Consani–Moscovici)

**What.** Weil's criterion: RH ⟺ a certain quadratic form built from
the explicit formula is positive on suitable test functions. The
Connes school has recently made this *finite and computable*: prolate
wave operators (arXiv:2310.18423), zeta spectral triples
(arXiv:2511.22755), and explicit (2N+1)×(2N+1) Galerkin matrices whose
deep spectrum windows Weil positivity (arXiv:2607.02828 in the same
stream). Positivity for each cutoff n, using only Euler factors of
primes < n, is equivalent to RH.

**Our angle.** These finite matrices are new enough that systematic
numerical exploration is thin; our infrastructure can compute their
spectra at scale, and — distinctively — the *hostile-review protocol*
can audit the claimed equivalences and constants in a literature that
most analytic number theorists do not read closely. There may also be a
family analog (Weil forms for Dirichlet L-functions) fitting our
certificate machinery: a positive-definite certificate for a finite
Weil form is exactly the kind of object we know how to state, check,
and Lean-formalize (finite-dimensional PSD certificates are
`decide`-adjacent).

**Difficulty / risk. GRAVEYARD (the program), fresh (the finite
objects).** Connes' program is 25+ years old with no zero moved; but
the finite Galerkin objects are 2023–2026 and computable. The honest
deliverable is spectral data + verified small-rank positivity
certificates, not RH.

**Night shift.** Implement the archimedean + small-prime Weil form for
a cutoff; compute spectra as the cutoff grows; reproduce one published
plot, then push one parameter beyond the published range and record
what happens.

## 8. Landau–Siegel zeros — and the Zhang preprint as a verification target

**What.** The possible real zero near s = 1 of L(s, χ_d), χ_d real: the
single worst confessed gap in unconditional multiplicative number
theory. Yitang Zhang's 2022 preprint (arXiv:2211.02515) claims
L(1, χ) ≫ (log D)^{-2022}, far beyond anything known. As of 2026 it is
neither accepted nor refuted: experts report substantive issues, and
the community has, remarkably, not produced a definitive referee
verdict in nearly four years.

**Our angle — heterodox but serious.** Not "prove no Siegel zeros."
Rather: the project's demonstrated capability is *adversarial
verification of hard analytic manuscripts at constant-level depth*
(af-review.md found confirmed errata in a released paper). A
systematic, public, constant-checked audit of Zhang's preprint — 
dependency graph, every lemma classified verified/repairable/broken,
in the H5-ledger style — would be a service the field visibly needs
and a demonstration no one else is positioned to give. Secondary
angle: Siegel-zero *consequences* (the "illusory world" literature:
Chowla from Siegel zeros, cf. the 2025 Cambridge paper on Chowla and
Landau–Siegel zeros) is a live, publishable area where conditional
reasoning is the whole game — comfortable territory for us.

**Difficulty / risk.** The audit is long (the preprint is ~100 pages of
dense discrete mean estimates) — multiple nights, and the outcome may
be "unresolved at depth k." Reputational care needed: the audit must be
flawless and neutral in tone. High value either way it lands.

**Night shift.** Night one: structure only. Build the lemma dependency
graph of 2211.02515, locate the sites experts have flagged, estimate
audit depth per site. Decide go/no-go on the full campaign afterwards.

## 9. Explicit-formula positivity, Bombieri-style variational and spectral dreams (survey level)

**What.** The broader positivity landscape: Bombieri's variational
refinements of Weil positivity, Hilbert–Pólya as a research program
(self-adjoint operator with the zeros as spectrum), Yang–Yau-style
spectral geometry analogies, the Berry–Keating H = xp heuristic and its
regularizations. Distinct from entry 7 in that no finite computable
object is on the table — these are frameworks.

**Our angle.** Thin. The honest use is a *survey with teeth*: apply the
obstruction-analysis methodology (our four-wall map style) to classify
which positivity approaches reduce to which known-hard statements. That
would be a genuinely useful document — the field lacks a modern
graveyard map — but it is entry 17's business (see below).

**Difficulty / risk. GRAVEYARD (flagged in full).** A century of
spectral dreams; every generation re-enters. No night-shift-sized
deliverable except reading. Fold into entry 17; do not enter alone.

**Night shift.** None standalone. Skip or absorb into 17.

# D. Statistics, moments, extremes

## 10. Pair correlation → simple zeros and gaps, family version

**What.** Montgomery's pair-correlation approach gives simple-zero
proportions and gap results; Goldston–Suriajaya (arXiv:2511.20059 and
earlier) tie pair-correlation hypotheses to critical-line proportions —
the very stream our 67.2% result combined. The family analog: prove
unconditional partial pair-correlation results for the Dirichlet family
at polylog height (the q-aspect F(α) for |α| < 1 should be accessible
by the same orthogonality + Weil toolkit), then run the
Goldston-machine on them.

**Our angle.** Direct continuation of existing strengths: the family
pair-correlation *numerics* already exist in-repo; the theorem-side
toolkit (orthogonality ranges, Kloosterman completion from W1) is
exactly what a q-aspect F(α) needs; and Goldston and Suriajaya are
already contacts of the project (letters/). A clean "family F(α) for
|α| < 1 at polylog height, with the constant" paper would slot into a
live conversation.

**Difficulty / risk.** Medium. The |α| < 1 range is classical-toolkit
territory; the interesting-but-hard part starts at α = 1 (as always).
Overlap risk with our own Part II machinery — audit first that this is
not just Theorem E's engine renamed.

**Night shift.** Derive the q-aspect F(α) main term for |α| < 1 from
the existing trace module; check it against the in-repo numerics; memo
on what is genuinely new versus repackaged.

## 11. Extreme values and moments in the family — the resonance method as window optimization

**What.** Extreme values of ζ (Bondarenko–Seip, arXiv:1704.06158:
max |ζ(1/2+it)| ≥ exp(c √(log T loglog T / logloglog T))) come from the
*resonance method*: choose a resonator polynomial maximizing a ratio of
quadratic forms. Moments of L-functions (state of the art surveyed in
arXiv:2509.20335; recent log-power improvements to the 4th–12th moments,
arXiv:2506.16766) are governed by similar optimization over Dirichlet
polynomials. Family versions: extreme central and near-central values
of L(1/2, χ) over χ mod q (recent activity: arXiv:2508.12205 for
quadratic twists).

**Our angle.** The height-axis night proved the project is unusually
good at *window/weight optimization against explicit constraints* — the
Ingham/K-box discovery is precisely the kind of move resonance-method
papers are made of (the K-box IS a resonator-shaped object). Porting
that optimization discipline to the resonator quadratic form in the
q-aspect at polylog height is a plausible source of a new constant or a
new range.

**Difficulty / risk.** Medium; crowded field, incremental results
likely; but the specific corner "resonance in the q-aspect at polylog
height with our windows" looks unclaimed. Downside bounded: the
optimization runs are themselves informative.

**Night shift.** Implement the Bondarenko–Seip resonator in the family
setting numerically; measure achieved large values against the
GUE/multiplicative-chaos prediction (cf. arXiv:2506.16115 for Dirichlet
L on the critical line and chaos); identify which window class wins.

## 12. The numerical laboratory at the polylog frontier — ratios-conjecture stress tests

**What.** The recipe/ratios conjectures predict all moments and
densities including lower-order terms. Numerical tests exist for ζ at
large height and for families at *bounded* height — but the polylog-
height regime (heights growing like powers of log q), exactly where our
theorems live, is a numerical no-man's-land: nobody computes there
because no one had a theorem there to check.

**Our angle.** Unique dogfooding: we have theorems with explicit
constants at polylog height, numerics infrastructure tuned to that
regime, and a certificate checker. A systematic data release —
1-level density, pair correlation, moments for the family with the
exact theorem windows, against ratios-conjecture predictions with
lower-order terms — would be both a consistency audit of our own
results and a citable dataset.

**Difficulty / risk.** Low difficulty, low risk, modest ceiling
(a data/consistency paper). High internal value: any discrepancy found
is either a bug in our constants or a discovery.

**Night shift.** Extend dirichlet_family.py to emit the ratios-
prediction overlay including the first lower-order term; run the sweep;
flag any window where theorem constant and empirical constant diverge.

# E. Effective and formalized mathematics

## 13. Explicit zero-free regions and explicit density — export the window technology

**What.** The explicit-constants industry: current records are
Mossinghoff–Trudgian–Yang (arXiv:2212.06867):
σ ≥ 1 − 1/(55.241 (log|t|)^{2/3}(loglog|t|)^{1/3}) and
σ ≥ 1 − 1/(5.558691 log|t|), plus explicit zero-density estimates
(Kadiri school; arXiv:2311.05136 near unity). These constants feed
directly into downstream explicit results (prime gaps, Goldbach-type,
primes in progressions) and are improved by better test
functions/trigonometric polynomials — an optimization game.

**Our angle.** Two-fold. (a) The K-box/Ingham window optimization and
the two-sided optimality proof from the height-axis night are exactly
the *kind* of lemma this industry consumes; auditing whether our window
class improves any current record constant is a bounded, honest
question. (b) These results are the most *useful-per-page* RH-adjacent
mathematics — an improvement is guaranteed citations from people who
compute with primes. Also the natural bridge to entry 14: explicit
constants are what Lean can certify.

**Difficulty / risk.** Medium. The incumbents are specialists who have
squeezed hard; expected gain is in the third digit, and possibly zero.
But the audit is cheap and the field is friendly to newcomers with
genuinely new gadgets.

**Night shift.** Take the MTY optimization problem as stated in
2212.06867 §"choice of trigonometric polynomial"; check whether the
K-box class (or the Gevrey-2 ramp with our verified constants) is
admissible in their framework and compute what constant it yields.
One night gives a numeric verdict.

## 14. Formalization-first targets: what Lean proof would actually get cited

**What.** Current state: PrimeNumberTheoremAnd (Kontorovich–Tao) has PNT
with error term and explicit-constant zero-free-region work in Lean;
Mathlib has L-functions, Dirichlet's theorem, and a formal *statement*
of RH (arXiv:2503.00959). Nobody has formalized: (a) a zero-*counting*
theorem (Riemann–von Mangoldt with explicit constants); (b) a
critical-line proportion theorem (Selberg's positive proportion, let
alone Levinson); (c) a *certified numerical verification* of RH to any
height (Platt-Trudgian-style interval-arithmetic Turing-method runs are
rigorous but not machine-checked proofs).

**Our angle.** The project already runs the only Lean campaign aimed at
counting-theorem cores (ZetaGap + vendored zeta-23-lean). Three
escalating targets: (i) Riemann–von Mangoldt in Lean — the natural
completion of what we vendor, and a prerequisite every future
formalization will import (citation magnet); (ii) Selberg's 1942
positive proportion — the first critical-line proportion ever
formalized, and *our own theorems' ancestor*; (iii) the moonshot: a
Lean-certified "RH true to height 10^k" via verified interval
arithmetic (even k = 6 would be a first and a methodological paper).

**Difficulty / risk.** (i) medium — hard analysis but classical;
(ii) hard — mollifier integrals in Lean are unexplored territory;
(iii) engineering-hard but mathematically shallow; the risk is
performance (interval arithmetic in Lean kernels is slow; `native_decide`
trust questions must be faced honestly).

**Night shift.** For (iii): prototype a certified evaluation of Z(t) at
one gram point in Lean with rational interval arithmetic; measure
seconds-per-zero. The number decides whether the moonshot is 10^3 or
10^7. For (i): inventory what the argument-principle infrastructure in
Mathlib is missing; file the gap list.

# F. Heterodox entries (labeled as such)

## 15. HETERODOX: The Lehmer-pair observatory — where RH is closest to false

**What.** Lehmer pairs — abnormally close pairs of zeros — are the
places where ξ is "nearly tangent" to zero, where the de Bruijn–Newman
lower-bound proof lives (Rodgers–Tao's Λ ≥ 0 is driven by such local
statistics), and where any failure of RH would announce itself first.
Systematically cataloging extreme close pairs and their local
neighborhoods across the known zero databases (Odlyzko's tables, LMFDB,
Platt's verified zeros) — and doing the same in the *q-aspect* for the
Dirichlet family, where no such catalog exists — is observational
astronomy for RH.

**Our angle.** Long-shift compute plus the family infrastructure gives
the q-aspect catalog cheaply; GUE predicts the extreme-value law of
minimal gaps (known asymptotics for random matrices), so every
catalogued extreme pair is a test of GUE in its most sensitive tail.
Connection to entry 4: Lehmer pairs are the certificates of Λ ≥ 0; a
new extreme pair sharpens the lower-bound side of the dBN bracket.

**Difficulty / risk.** Heterodox because it is deliberately
observational, not theorem-driven; the ceiling is a data paper plus
possibly a sharpened Λ lower-bound constant. But it is safe, novel in
the family aspect, and feeds entries 4 and 12.

**Night shift.** Pull Odlyzko's high zeros; compute the normalized
minimal-gap distribution against the GUE prediction; then run the
family sweep for q ≤ 10^4 and produce the first q-aspect close-pair
catalog.

## 16. HETERODOX: Adversarial conjecture farming — attack the equivalents, not RH

**What.** RH has dozens of elementary equivalents (Robin's inequality
σ(n) < e^γ n loglog n for n > 5040; Lagarias's σ(n) ≤ H_n + e^{H_n}
log H_n; Báez-Duarte's; Li's; the Farey-fraction/Franel–Landau form;
redheffer-matrix determinants). Treat each as an *attack surface*:
run large-scale, structured searches for near-violations, and study the
near-violators (colossally abundant numbers for Robin, etc.) as
mathematical objects. The point is not to refute RH (we expect not to);
it is that near-violation structure is theorem fodder — e.g. Robin's
inequality is *known* unconditionally for various residue classes, and
extending the unconditional cases is real, publishable number theory
at accessible difficulty.

**Our angle.** Massive cheap search + hostile-verification hygiene
(near-misses get audited, not celebrated) + Lean: several equivalents
are arithmetic enough that unconditional partial results (e.g. "Robin
holds for all n ≡ a mod m of the form ...") are formalizable
end-to-end — combining our two most distinctive capabilities on one
target.

**Difficulty / risk.** Heterodox because the expected headline is
modest and the activity looks like recreational number theory from the
outside. Kept honest by the deliverable rule: each night must end in
either a dataset, an unconditional lemma, or a formalized statement.

**Night shift.** Recompute the colossally-abundant frontier for Robin
past the current published search bound; verify the known unconditional
residue-class cases in Lean as a pilot.

## 17. The obstruction atlas — make the graveyard map a deliverable

**What.** The project's most unusual *methodological* products are the
four-wall map, the quasi-RH-hard calibration (any absolute-value
control of small-conductor blocks implies a vertical zero-free strip —
part2-dispersion-draft.md §9(b)), and the two-sided window-optimality
theorem. Generalize this into a public atlas: for each named approach
family (mollifier/ratio, density, dispersion, positivity, spectral,
criterion-based), state *precisely* which auxiliary statement the
approach reduces to, and classify that statement as
known / open-but-unconditional-track / RH-hard-by-calibration — with
proofs of the calibrations where possible.

**Our angle.** Nobody else does this rigorously: folklore "everyone
knows mollifiers cap out" exists, but written calibration theorems
("this bound at this strength implies this zero-free region, hence is
RH-hard") mostly do not — ours is the only one of its kind we have
seen for the dispersion route. The hostile-review protocol is exactly
the right instrument, and Lean can hold the calibration lemmas. This is
also the entry that makes every *failed* night shift elsewhere
retroactively valuable: failures become atlas entries.

**Difficulty / risk.** The risk is scope creep and the "survey nobody
asked for" trap; kept honest by requiring each atlas entry to contain
at least one *proved* calibration lemma, not literature summary. The
Hua–Yang assessment and the CLLR audit are two entries already
half-written in-repo.

**Night shift.** Draft the atlas schema; port the project's three
existing calibrations into it; prove one new small calibration (e.g.
the precise zero-free strip implied by a hypothetical mollifier
improvement past the Levinson barrier — folklore, likely never written).

---

# The top-3 shortlist, by expected value per night shift for THIS project

**1. Entry 2 — the function-field laboratory.** Highest information
per compute-hour on the board. It attacks our *own* live question (is
Wall 2 architectural or arithmetical?) in a domain where every answer
is unconditional and exactly computable, it produces transferable
evidence for the Zone D campaign already running, and the entry cost is
one night of finite linear algebra. Even the disappointing outcome
("the wall trivializes for archimedean reasons") sharpens the Wall 2
premises, which are currently the project's frontier. No other entry
feeds the existing arc this directly.

**2. Entry 1 — the symplectic port (quadratic characters).** Highest
theorem-per-machinery reuse. The project's engine was built once at
great cost and has now been verified hostile-review-clean; running it
over the symplectic family is the classic "second paper from the same
machine" move, lands in a family with different symmetry (so the result
is genuinely new, not incremental), and the polylog-height floor
question there is unclaimed territory. The one new module
(Poisson/Jutila orthogonality) is well-documented classical technology.
Risk is bounded and visible after one scoping night.

**3. Entry 14 — formalization-first (Riemann–von Mangoldt, then
Selberg 1942).** Strategic rather than tactical. The Lean campaign
already exists and is the project's most defensible moat; RvM with
explicit constants is the missing keystone every future formalization
(including our own FamilyTheorem spec, and anyone else's proportion
theorem) must import — a rare case where being first is cheap and the
citation stream is structural. It also compounds: entries 4, 13, 16,
17 all gain a certified substrate. The certified-verification moonshot
(iii) should be scoped by the one-night prototype before any promises.

**Runners-up.** Entry 4 (dBN) is the most headline-shaped but gated on
a one-night audit that may return "no cheap win" — run the audit, then
decide. Entry 13 (explicit windows) is the cheapest possible test of
whether the K-box discovery has export value — worth its single night
soon. Entry 8 (the Zhang audit) is the highest-variance item on the
list; it deserves a deliberate go/no-go discussion with Fredrik, not a
casual night.

---

## Sources consulted (state-of-the-art grounding, Aug 2026)

- Polymath 15, arXiv:1904.12438 (Λ ≤ 0.22); Rodgers–Tao, Forum Math. Pi
  (Λ ≥ 0); km-git-acc/dbn_upper_bound (GitHub).
- Platt–Trudgian, arXiv:2004.09765 / Bull. LMS 2021 (RH to 3·10^12).
- Mossinghoff–Trudgian–Yang, arXiv:2212.06867 (explicit zero-free
  regions); arXiv:2311.05136 (explicit density near unity).
- Zhang, arXiv:2211.02515 (Landau–Siegel; unresolved status per public
  discussion through 2026).
- Connes–Moscovici, arXiv:2310.18423 (prolate wave operators);
  Connes–Consani–Moscovici, arXiv:2511.22755 (zeta spectral triples);
  arXiv:2607.02828 (truncated Weil form).
- Qin–Wu, arXiv:2504.11916 (7/19 non-vanishing); arXiv:2508.12205,
  arXiv:2306.16886 (quadratic central values).
- Goldston–Suriajaya, arXiv:2511.20059 (zeta zeros on the critical
  line); Pratt–Robles–Zaharescu–Zeindler, arXiv:1802.10521 (5/12).
- Báez-Duarte, arXiv:math/0202141; Hardy-space stream arXiv:2203.05030.
- Bondarenko–Seip, arXiv:1704.06158 (extreme values); moments survey
  arXiv:2509.20335; arXiv:2506.16766 (4th-moment error term);
  arXiv:2506.16115 (Dirichlet L and multiplicative chaos).
- Function-field statistics: arXiv:2607.06022 (symplectic
  correlations); Tao's 2019 function-field zeta statistics notes.
- Lean: PrimeNumberTheoremAnd (Kontorovich–Tao); arXiv:2503.00959
  (zeta and L-functions in Mathlib, incl. formal RH statement).
- In-repo: MAP.md, PLAN.md §§A+–C, strip-theorem.md v0.5,
  part2-dispersion-draft.md §§9–10, hua-yang-assessment.md
  (arXiv:2608.16034).
