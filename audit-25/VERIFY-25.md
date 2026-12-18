# VERIFY-25: hostile verification of the 2.5 batch

Sun 15 November 2026, 18:15 CET. Object: `git diff HEAD -- latex/family-theorem.tex
latex/review-package.tex` (2.4.8 to 2.5), read in the working tree with context.

Verdict in one line: no FATAL finding; two SERIOUS (one method description of
Johns that the source explicitly disclaims; one omission in the dated priority
record); eight MINOR; five TASTE. Every date, theorem number, constant and
quotation in the batch was checked against the source itself.

## 0. Evidence used

| Tag | Source | How read |
|---|---|---|
| HYb | Hua-Yang companion, arXiv:2609.27808v1, `external-review/hua-yang-2609.27808v1.pdf` (sha256 `9a62dc57...`, identical to the scratchpad copy) | the text extraction `hy26b.txt`, all 1720 lines; "l.N" below is a line of that file |
| HY2 | Hua-Yang, arXiv:2608.16034v2, `external-review/hua-yang-2608.16034v2.pdf` | `pdftotext -layout`; abstract, Sections 1, 2, 7.2, 11, 12, acknowledgements, references |
| HY1 | the same, version 1, `external-review/hua-yang-2608.16034.pdf` | `pdftotext -layout`; abstract, Section 7.2, search for "Gevrey" |
| J | Johns, `paper/main.tex` and `paper/lemmas/*.tex` at commit `42c1fda`; "J l.N" is a line of `main.tex`; numbering taken from the PDF (`external-review/johns-dirichlet-critical-zeros-42c1fda.pdf`, sha256 equal to `paper/main.pdf` of the clone) | Sections 1, 3, 5.4-5.6, 6.2 statements, 7.3, 8, AI-use statement, Appendix A.4; `CITATION.cff`, `refs.bib`, `git log` |
| arXiv | `export.arxiv.org/api/query?id_list=2609.27808,2608.16034v1,2608.16034v2`, queried 15 Nov 2026 17:06 UTC | `<published>` and `<updated>` fields |
| WL | `WORKLOG.md`, `letters/hua-yang-letter.md` | this project's own acts only |
| Art | the article itself | Sections 1, 2, 8 (closing paragraph), 9, 10 |
| Num | own recomputation, `scratchpad/verify25/scripts/recompute.py` (numpy, floating point, reads no third-party file) | closed form, Euler product, extremal problem |

arXiv API result: 2608.16034v1 published 2026-08-17T03:01:23Z; 2608.16034v2
updated 2026-08-24T05:49:35Z; 2609.27808v1 published and updated
2026-08-18T05:51:31Z (one version only).

Numerical recomputation (Num): `2 - m_F(lambda) = 1 - 1/(3 lambda^2)` at
`F = min(beta,1)` for lambda = 1, 1.25, 1.5, 1.75, 2 (agreement to 1e-10);
`E = prod_p (1 - p^-2 - p^-3) = 0.4791453...`; `2/(E(1 - eta^2)) = 4.17499` at
eta = 0.0146 and `4.175001` at eta = 0.0147; `8/(3E) = 5.565465`. Step functions
with 400 cells give `p(2; F_1) >= 0.932282`, `p(2; F_1.2688) >= 0.885912`,
`p(2; F_4.175) >= 0.738253`, `p(2; F_5.5657) >= 0.722418`, `p(1; F_1) >=
0.672501`, `p(3/2; F_1) >= 0.865674`, `p(5/4; F_5.5657) >= 0.722416`; the
constant profile at support 2, C = 1 gives 0.916667 = 11/12. All agree with the
source's printed values to the last printed digit.

Mechanical gates re-run here: `scripts/math_freeze_check.py` old-vs-new on the
article: 114 blocks old, 115 new, none changed or removed, one added (the display
of Section 9); on the review package: 15 and 15; both PASS.
`scripts/check_consistency.py`: PASS, 0 failures, 41 warnings.

## 1. Verdicts, sentence by sentence

C = CORRECT, I = INACCURATE, U = UNSUPPORTED. A finding number in the last
column means the sentence is correct as far as it goes but is the subject of a
finding in Section 2.

### Abstract

| # | Sentence (abridged) | Verdict | Source location and quotation | Finding |
|---|---|---|---|---|
| A1 | Hua and Yang prove 0.6725... for this family at every height (log q)^A, A > 1, by the same architecture, in arXiv:2609.27808 (arXiv date 18 August 2026) and in the second version of arXiv:2608.16034 (24 August 2026) | C | HYb Cor. 2.3 (l.193-202): "In particular this holds for every fixed T = (log q)^A with A > 1"; family l.26 "the unweighted family of the q - 2 nonprincipal characters modulo q". HY2 Thm 2.1 with Remark 2.2: "Every fixed-power scale T = Q^xi with xi > -1 is permitted after choosing A_0 > max{xi, 0}", Q = log q. Architecture, checked in the working sections: HYb (10) the sampled matrix, Section 5.1 `r_L(u) = R_s(L/2 - u) R_s(L/2 + u)` (the taper), l.951-956 orthogonality for X < q - 1, Lemma 8.2 rank-trace; HY2 (2.5.1)-(2.6) Gevrey class, Section 11 `psi_n = (v*)^{1/2} zeta_n` with Gevrey cutoffs `zeta_n`, Section 7.2, Section 8. Dates: arXiv API | |
| A2 | the proof given here was developed independently and first deposited on 17 August 2026 | C | WL l.2145: "17/8 ~15:50: ZENODO DEPOSIT PUBLISHED" (local time); independence rests on WL l.2864 (Hua-Yang first read on 19 August) | S2 |
| A3 | A conditional counterpart ..., for a conductor-averaged family, is stated under a zero-free-strip hypothesis | C | Art Theorem S, Section 10 | |
| A4 | Johns has since proved an unconditional bound 0.9322 - eps in a weighted family of that kind | C | J Thm 1.1 (l.86-92): "liminf_{Q} inf_T N_0^s/N >= p(1) - eps >= 0.9322 - eps"; J Section 1.4(5): "No form of GRH, no zero-free region for any L(s, chi) ... is used" | |

### Introduction

| # | Sentence (abridged) | Verdict | Source location and quotation | Finding |
|---|---|---|---|---|
| I1 | Hua and Yang treat the same family in two papers and reach the Montgomery-Taylor constant in both | C | as A1 | |
| I2 | The second version of HY26 (24 August 2026) covers a height range that contains this window, and HY26b (arXiv date 18 August 2026) covers every T = (log q)^A with A > 1 | C | HY2 (2.1); HYb Cor. 2.3 | T4 |
| I3 | Their architecture is the one used here: a finite compression of the explicit formula with a Gevrey taper, exact character orthogonality below the modulus, and a rank-trace certificate | C for both papers cited | HY2 abstract "a finite Gevrey Gabor compression of Weil's Hermitian form"; Section 11: "zeta_n(s) = Theta_s(n(s+1/2) - 1) Theta_s(n(1/2 - s) - 1) ... psi_n = (v*)^{1/2} zeta_n"; intro "exact character orthogonality for prime polynomials of length q^lambda < q". HYb l.102 "a Gevrey endpoint taper", Lemma 4.2, l.951, Lemma 8.2. (Version 1 has no Gevrey window: HY1 abstract "a finite smooth Gabor compression"; the sentence cites version 2, so it stands.) | |
| I4 | their bound for the class nm = 1 (mod q), (7.9)-(7.10) of Section 7 of HY26, is the involution argument of Lemma 4.4 | C | HY2 Section 7.2: "Inversion modulo q, restricted to [2, X], is a partial permutation; therefore Cauchy-Schwarz gives (7.10)" | S2 (the same two displays, same numbers, are in HY1) |
| I5 | In HY26 they add Selberg's family-averaged argument estimate and the Hiary-Zhao zero-density estimate, for the counting denominator and a good-bad character decomposition, which carry the height range down to (log Q)^{1+eta}/Q | C | HY2 Section 1: "an endpoint-safe family counting formula and a zero-density shell argument give the denominator and the good-bad character decomposition"; HYb l.100: "The public paper uses Hiary-Zhao low-height inputs, exceptional-character deletion" | T4 |
| I6 | HY26b works at growing height with a localization theorem in trace and nuclear norm and without the zero-density input | C | HYb Thm 5.6 with (21)-(23); Prop. 5.7 proof uses only the local count (7): "Thus (20) holds with n = l and p = 1"; the words "zero-density" occur in HYb only at l.102 and l.1651, both describing the other paper; no Selberg or Hiary-Zhao reference in its list of 18 | |
| I7 | Both add a variational step for the constant | C | HY2 Section 11, Prop. 11.1; HYb Prop. 5.4 | |
| I8 | Each of the two theorems contains Theorem 1.1 as a statement | C | Family, window (T, 2T], counting with multiplicity, simple-on-line and all-distinct counts coincide (HY2 (2.2)-(2.3); HYb l.146-160; Art Section 1). T = (log q)^{2+eps_0} lies in HY2 (2.1) for A_0 >= 2 + eps_0 and is full-bandwidth admissible in HYb. C_MT - o(1) and liminf >= C_MT each give >= 2/3 for large q, hence 2/3 - O(1/log log q); C_d = 0.836... > 5/6 | |
| I9 | The proof given here was developed independently and first deposited on 17 August 2026, before the arXiv date of HY26b and before the second version of HY26 | C | WL l.2145 (17 Aug about 13:50 UTC); arXiv API (18 Aug 05:51 UTC; 24 Aug 05:49 UTC) | S2 |
| I10 | the involution bound of Lemma 4.4, which replaced a weaker count in this article on 5 September 2026, is the argument of their (7.9)-(7.10) | C | as I4 | M4 |
| I12 | Johns has since proved unconditional bounds in a weighted conductor-averaged family, by a route that needs only an upper bound for the second moment | C | J Remark 3.5 ("Only an upper bound is needed"): "We therefore need the trace asymptotically and the second moment only from above" | |

### Section 2, note of 15 November: the companion

| # | Sentence (abridged) | Verdict | Source location and quotation | Finding |
|---|---|---|---|---|
| N1 | HY26b carries the arXiv date 18 August 2026 under an identifier of September 2026 | C | HYb l.11 "arXiv:2609.27808v1 [math.NT] 18 Aug 2026"; arXiv API | T5 |
| N2 | the versions of this article through 2.4.8 do not cite it | C | `git show HEAD:latex/family-theorem.tex` has no occurrence of 2609 | |
| N3 | Its Theorem 2.2 and Corollary 2.3 give the Montgomery-Taylor constants for the nonprincipal characters modulo a prime q at every height T with l^s = o(T) for some fixed s > 1, l = log(qT/2 pi), and log T = o(log q), in particular at every fixed T = (log q)^A, A > 1 | C | HYb Def. 2.1 (l.125-141): "It is full-bandwidth admissible if moreover lambda_bw(T) = 1. Under (1), this is equivalent to log T = o(log q)"; Cor. 2.3 | |
| N4 | Its Remark 2.4 gives the constants of bandwidth 1/(1+theta) at T = q^{theta + o(1)} | C | HYb l.205: "If instead T = q^{theta+o(1)} with fixed theta > 0, then lambda_bw(T) = (1+theta)^{-1}, so Theorem 2.2 remains valid with the corresponding reduced-bandwidth constants" | |
| N5 | The statement of Theorem 1.1 follows from it, as it does from the second version of HY26 | C | as I8 | |
| N6 | The paper describes its method as a Gevrey endpoint taper, complex-strip decay and a localization theorem in trace and nuclear norm, with character orthogonality for the two family traces and a rank-trace inequality | C | HYb l.102-104 and l.88-92; confirmed in Lemma 5.3, Thm 5.6, Props 7.1-7.2, Lemma 8.2 | |
| N7 | for the class nm = 1 (mod q) it uses, before its (38), that inversion modulo q is an involution | C | HYb l.1452-1456: "inversion is an involution on the relevant set ... Lemma 6.1 therefore bounds all these terms by O(qL^3 + XL^2) (38)". The step is performed in Lemma 6.1 (l.1037-1042): "On the set S above, inversion is an involution, so sum |c_n c_{iota(n)}| <= ... << L^2" | M4 |
| N8 | It cites Remark 7.2(iii) of [paper] for the suggestion of polylogarithmic height with a Gevrey taper | C | HYb l.109-111: "An earlier version suggested that character averaging might permit polylogarithmic height with a different Gevrey taper, without carrying out that argument [5, Remark 7.2(iii)]"; [5] is the manuscript of 10 August 2026, the article's `paper` | |
| N9 | and it does not cite the present deposit | C | HYb references [1]-[18]; no occurrence of "zenodo" or of the author's name in the text | |
| N10 | Its arXiv date precedes the correspondence mentioned in the note of 25 August, which began on 19 August | C | WL l.2963 (letter drafted 19 Aug 22:16) and l.2993 ("three letters sent" 19 Aug 22:40, local time) | |
| N11 | The first deposit of this article, of 17 August 2026, precedes that date in turn | C | WL l.2145 | T1, S2 |

### Section 2, note of 15 November: Johns

| # | Sentence (abridged) | Verdict | Source location and quotation | Finding |
|---|---|---|---|---|
| J1 | Johns (Zenodo, 30 September 2026) treats the primitive characters of conductor q in [eta Q, Q] with the weights w(q/Q) q/phi(q) at heights (log Q)^{a_0} <= T <= (log Q)^{A_0} | C | J l.63-66, l.73; date: `git log` commit `1372ef5`, 2026-09-30 21:17 UTC, "Add Zenodo DOI (10.5281/zenodo.23070759)"; `CITATION.cff` (month 9) | |
| J2 | For w(u) = u^{-2} on [eta, 1] and for a smoothed form of it, its Theorem 1.1 gives the weighted proportion 0.9322 - eps of simple zeros on the critical line once eta <= eta_0(eps), unconditionally | C | J (1.2), Thm 1.1 | M5 |
| J3 | Its Theorem 1.4 extends the bound to T <= Q^{kappa_1} with constants that decrease to the Montgomery-Taylor value | C | J Thm 1.4(a); l.168: "As kappa -> infinity the sharp constant decreases to the Montgomery-Taylor value p(1; F_1) = 0.6725..." | M3 |
| J4 | its Corollary 1.5 gives 0.7224 - o(1) for the conductors in [Q/2, Q] with the weights q/phi(q) | C, range omitted | J Cor. 1.5 (l.146-148): "uniformly for l^{a_0} <= T <= Q^kappa ... at least 0.7224 - o(1) for kappa = 3, 0.7203 - o(1) for kappa = 5 and 0.7102 - o(1) for kappa = 10". Numbering confirmed in the PDF: Theorem 1.4 (Polynomial height), Corollary 1.5 (The dyadic family) | M3 |
| J5 | Its families are conductor ranges; the characters of one prime modulus are not among them | C | J Def. 2.1 (admissible w: bounded variation, `int u w(u) du > 0`); Section 1.4(3): "Nothing is asserted about any single L(s, chi) or about a single modulus" | |
| J6 | The paper's AI-use statement says that its arguments, computations and text were generated by AI agents and that the author did not check every step of the written proofs | C | J l.879: "The mathematical arguments, the numerical computations and the text were generated by instances of Claude Opus 5.5 (Anthropic) working as coordinated agents ... The author ... did not independently check every step of the written proofs" | |
| J7 | Its Theorems 1.1 and 1.4(a) are formalized in Lean 4 | C | J Section 1.4(7), Appendix A.4; `CITATION.cff`: "Theorems 1.1 and 1.4(a) are machine-checked in Lean 4" | |
| J8 | an independent rebuild and audit of that formalization accompanies this deposit, and its other theorems were not checked here | own act; not re-run by me | `johns-assessment/` exists with README, build, audit and checker logs | Section 3 |
| J9 | Its table of related results lists the present deposit | C | J Table 1 (l.186): "Pruzelius [Pru26], chi mod q, q prime, simple, on line, 2/3, none"; `refs.bib` Pru26: doi 10.5281/zenodo.21980224 | |

### Section 9, paragraph of 15 November

| # | Sentence (abridged) | Verdict | Source location and quotation | Finding |
|---|---|---|---|---|
| P1 | Johns proves an unconditional completion by a route of this type | C as to the route | J Section 1.5: "an upper bound for a positive semidefinite form is exactly what a large sieve inequality provides" | M1 |
| P2 | The inequality of Lemma 3.2 needs an upper bound for the family second moment and not its asymptotic, so P(lambda) is not required | C | Art Lemma 3.2 (second moment with a minus sign); J Remark 3.5 | |
| P3 | With a nondecreasing majorant F on [0, lambda], his certified proportion is 2 - inf_f { int f^2 + iint f(x) f(y) F(\|x - y\|) }, the infimum over even f >= 0 of integral 1 supported in [-lambda/2, lambda/2] | C | J (1.5) (l.124-128): "For beta in [1,2] and a nondecreasing F: [0, beta] -> [0, infinity) put p(beta; F) := 2 - inf{Q_F(f): f >= 0 even, f in L^2, supp f in [-beta/2, beta/2], int f = 1}" | M5 |
| P4 | The constant profile gives 2 - m_F(lambda), which is H_2(lambda) at F(beta) = min(beta, 1) | C | Art Section 9 display; recomputed by hand and numerically (Num): f = 1/lambda gives 1/lambda + (2/lambda^2) int_0^lambda (lambda - beta) F(beta) d beta; for 1 <= lambda <= 2 this is 1 + 1/(3 lambda^2) | |
| P5 | His majorant on [0, 2] is beta on [0, 1] and a constant C on (1, 2] | C | J l.79: "F_C(alpha) = alpha for 0 <= alpha <= 1 and F_C(alpha) = C for 1 < alpha <= 2" | |
| P6 | at C = 1 the optimal profile at lambda = 2 raises H_2(2) = 11/12 to 0.9322 | C | J Prop. 7.3, l.96 "p(1) = 0.93228..."; Num: 0.932282 with 400 cells, flat profile 0.916667 | |
| P7 | The majorant comes from three steps | C | J Section 1.5 (i)-(iii) | |
| P8 | Lambda is replaced by Lambda - Lambda_R with a truncated divisor sum; this changes the sums over the primitive characters of conductor at least eta Q by O(Q^{-A}) and lowers the mean square of the coefficients from log n to about log Q | C except the scope clause, which is I | J Lemma 5.6 (B1): "For every chi in F, every \|t\| <= 3T and every A > 0: S_chi[a^sharp](t) << Q^{-A}"; its proof: "In particular no condition such as R_j < eta Q is needed"; the period bound [q, r] <= Q R_j uses q <= Q. J Lemma 5.7 (B2): density at most (1 + o(1)) min(alpha, 1 + 2 eps_3) l | M2 |
| P9 | The sums are localized in time | C | J Lemmas 5.9-5.11 | |
| P10 | A large sieve inequality for the weighted family is then proved with constant C, and C -> 1 as eta -> 0 for the weights u^{-2} | I | J l.747 (after Thm 5.16): "Theorem 1.1 does not go through LS(C) with C -> 1; it uses the structured substitute of Section 6.2, which only concerns the vectors that actually occur." J Remark 3.5: "A bound that holds only on a subclass of vectors does not [feed directly into the certificate]: the exact Toeplitz identity ... holds only on sifted (Q-rough) vectors". J Prop. 6.21 is titled "sharp large sieve on Q-rough vectors" | S1 |
| P11 | No zero-free-strip input is used, and in that limit there is no constant loss | C | J Section 1.4(5); Lemma 6.22: "C_T^+(w_eta) <= 1 + 42/L_eta, C_T^+(w_eta^sm) <= 1 + 83/L_eta" | |
| P12 | For the weight 1_{[eta,1]} with eta <= 0.0146 and for the dyadic weight 1_{[1/2,1]} the classical large sieve gives C <= 4.175 and C <= 5.5657, hence the proportions 0.7382 and 0.7224 | C | J l.144: "C_cl(w) = 2/(E(1 - eta^2)) <= 4.175 for eta <= 0.0146 ... for the dyadic weight, C_cl(w) = 8/(3E) = 5.56546... <= 5.5657"; Thm 1.4(c); table after Thm 1.4, row kappa = 0: 0.738253, 0.722418; at polylogarithmic height also J Section 8.2(b): "Theorem 5.16 with C = 4.175 then gives liminf N_0^s/N >= 0.738236". Constants recomputed (Num). The classical large sieve gives LS(C) on all vectors here, so the sentence is right at these heights | M5 |
| P13 | The obstruction analysis cited above concerns the evaluation of P(lambda), which this route avoids | C | Art Section 9: "What remains of P(lambda) is quantified in the obstruction analysis ... along the route analysed there" | |
| P14 | Theorem S is conditional and concerns the weights W(q/Q); in the family with the weights u^{-2} the unconditional bound of Johns exceeds its limiting value 11/12 | C | Art Theorem S; J Thm 1.1 | T3 |

### Provenance, bibliography, review package

| # | Sentence (abridged) | Verdict | Source | Finding |
|---|---|---|---|---|
| C1 | the audits of the versions since 2.4.2 (audit-242/, audit-247/), and the independent rebuild and audit of the Lean formalization of Johns (johns-assessment/) | C | directories exist | M7 |
| B1 | HY26b entry: title, identifier, version 1, arXiv date 18 August 2026 | C | arXiv API title "Gevrey localization for simple and distinct zeros in a prime-modulus Dirichlet family" | |
| B2 | Johns26 entry: title, Zenodo DOI 10.5281/zenodo.23070759 (30 September 2026), commit 42c1fda (8 October 2026) | C | `CITATION.cff` (concept DOI); `git log`: `42c1fda` 2026-10-08 11:49 UTC; `paper/` last changed 2026-09-30 18:30 UTC, before the DOI commit | |
| R1 | review package: Version 2.5 changes no theorem or lemma statement, no display of Part I and no constant against Version 2.4.8 | C | math_freeze_check PASS; the one new display is in Section 9 (Part II); the diff changes no number of the article's own | |
| R2 | review package: the companion gives the Montgomery-Taylor constant at every height (log q)^A, A > 1; Johns's bounds bear on the conditional Part II and not on the statements quoted in this package | C | HYb Cor. 2.3; the package quotes H_2 only as "a consistency check, not a proof" | |

## 2. Findings

### FATAL

None.

### SERIOUS

**S1. Section 9: the large sieve step is described as something the source
says it does not prove.** (P10)

The sentence "A large sieve inequality for the weighted family is then proved
with constant $C$, and $C \to 1$ as $\eta \to 0$ for the weights $u^{-2}$"
asserts the hypothesis LS(C) of the source (its Hypothesis 5.15: a bound for the
family form on all vectors of an interval) with C tending to 1. The source proves
LS(C) only with C = C_G R_w, which tends to 1.2688 (Corollary 6.8; this is
Theorem 1.2, proportion 0.8859). For Theorem 1.1 it states: "Theorem 1.1 does not
go through LS(C) with C -> 1; it uses the structured substitute of Section 6.2".
What tends to 1 is the constant C_T^+(w) of a positive semidefinite Toeplitz form
that is bounded on all vectors of an interval of at most Q^{2-eps} integers and
dominates the family form only on vectors supported on integers free of prime
factors up to Q (Lemma 6.17, Proposition 6.21, Lemma 6.22); the flattened vector
is not of that kind and enters through that form after a swap (Proposition 6.24).
The article's abstract-level paraphrase drops the qualification that the source's
own abstract keeps ("a sharp large sieve bound, valid on all vectors, for a
positive semidefinite Toeplitz form that dominates the family form on sifted
vectors"). This is the failure mode of 2.4.7: the description fits the summary and
not the section that does the work.

Proposed replacement:

> A large sieve inequality with constant $C$ is then proved, on intervals of at
> most $Q^{2-\varepsilon}$ integers, for a positive semidefinite Toeplitz form
> that dominates the weighted family form on the integers free of prime factors
> up to $Q$; the flattened coefficients enter through that form
> (Propositions~6.21 and~6.24 of \cite{Johns26}). For the weights $u^{-2}$ and
> their smoothed form, $C \to 1$ as $\eta \to 0$ (its Lemma~6.22). For the
> family form on all vectors the constant proved in that limit is $1.2688$,
> which gives $0.8859$ (its Theorem~1.2).

**S2. The dated record omits the one date on which Hua and Yang were first.**
(A2, I9, N11, and the unchanged note of 25 August)

No sentence is false. The batch now sets the deposit date against two dates
(18 August, 24 August) in the abstract, the Introduction and Section 2. It does
not say that version 1 of arXiv:2608.16034 was posted on 17 August 2026 at
03:01 UTC (arXiv API), about eleven hours before the first deposit
(WORKLOG l.2145 and l.2868). Version 1 already contains the finite compression,
exact orthogonality below the modulus, the rank-trace inequality, the
variational step, and the displays (7.9)-(7.10) with the partial-permutation
argument, under the same numbers (HY1 Section 7.2); it lacks the Gevrey window
and growing height. A reader of "by the same architecture ... first deposited
on 17 August 2026" will infer priority for the architecture in this family. The
dated facts support priority only for the statement at polylogarithmic height,
and by sixteen hours over a submission date. The Introduction's "the involution
bound ..., which replaced a weaker count in this article on 5 September 2026, is
the argument of their (7.9)-(7.10)", placed after "before the second version",
also lets the reader date that argument to 24 August; it was public before the
first deposit. The only trace of version 1 is in the bibliography entry.

Proposed addition to the note of 15 November, after "precedes that date in
turn":

> Version~1 of \cite{HY26} was posted on 17 August 2026 at 03:01 UTC, some
> hours before that deposit. It treats the heights $(\log q)^{-\alpha}$,
> $0 < \alpha < 1$, with a smooth window, and already contains the compression,
> the orthogonality step with (7.9)--(7.10), the rank--trace inequality and the
> variational step.

Proposed change in the Introduction: "first deposited on 17 August 2026, some
hours after version~1 of \cite{HY26}, which treats shrinking height, and before
the arXiv date of \cite{HY26b} and the second version of \cite{HY26}". In the
abstract, "the proof given here, at polylogarithmic height, was developed
independently and first deposited on 17 August 2026" would confine the claim to
what the dates support.

### MINOR

**M1. Section 9, "Johns proves an unconditional completion": the noun has lost
its referent.** (P1; the deleted sentence)

In 2.4.8 "that family admits an unconditional completion" referred to the
family of Remark 7.2 of AF26. With the sentence deleted, "an unconditional
completion" directly after the paragraph on that remark can be read as "Johns
proves the remark". He does not: his admissible weights are supported in
[eta, 1] with eta > 0, and his Section 8.6 says of the remark that it "gives no
details", that for the weight (1 - q/Q)^2 his method gives an uncertified
constant 2.03 and "would give p(2.03) = 0.805" at bandwidth 2, and "we do not
pursue the comparison further". On the deleted sentence itself: no mathematical
fact is lost. "Without zero-free-strip input" is carried by "No zero-free-strip
input is used"; "at the price of the constant" is carried for the remark's own
family by the retained "It carries a constant loss where P(lambda) asks for an
asymptotic" and corrected for log-wide weights by "in that limit there is no
constant loss"; the conditional "if the remark's omitted details hold" is
carried by "states without proof". The ledger in `CHANGES-25.md` classifies the
deletion; what it does not record is that the status of the remark's family is
no longer stated.

Proposed replacement for the first sentence:

> Johns \cite{Johns26} proves unconditional bounds by a route of this type, in
> a family with other weights (Section~\ref{sec:prior}); the proportions of
> Remark~7.2 of \cite{AF26} for the weights $(1 - q/Q)^2$ remain without a
> published proof.

**M2. Section 9, "the primitive characters of conductor at least $\eta Q$".**
(P8) Lemma 5.6 of the source is for the characters of the family (conductor in
[eta Q, Q]) and |t| <= 3T. The lower bound eta Q plays no part ("no condition
such as R_j < eta Q is needed"); the upper bound Q does (period [q, r] <= Q R_j).
As written the clause claims the bound for conductors above Q, which the source
does not give. Proposed: "this changes the character sums of the family at
heights $|t| \le 3T$ by $O(Q^{-A})$".

**M3. Section 2, the range of 0.7224 and "decrease to".** (J3, J4) Corollary 1.5
states 0.7224 uniformly for (log Q)^{a_0} <= T <= Q^3 (0.7203 to Q^5, 0.7102 to
Q^10). Placed after "T <= Q^{kappa_1}" with no range, the sentence reads as if
0.7224 held to every fixed power. The constant of Theorem 1.4(a) at T = Q^kappa
is p((2+kappa)/(1+kappa); F_1), which tends to the Montgomery-Taylor value as
kappa -> infinity and does not reach it for fixed kappa_1. Proposed:

> Its Theorem~1.4 covers $(\log Q)^{a_0} \le T \le Q^{\kappa_1}$ with a
> constant depending on $\kappa = \log T/\log Q$ that tends to the
> Montgomery--Taylor value as $\kappa \to \infty$, and its Corollary~1.5 gives
> $0.7224 - o(1)$ for the conductors in $[Q/2, Q]$ with the weights
> $q/\varphi(q)$, uniformly for $(\log Q)^{a_0} \le T \le Q^3$.

**M4. Two pointers into Hua-Yang.** (I10, N7) (a) In the Introduction "their
(7.9)-(7.10)" now follows a sentence naming both papers; the companion has no
(7.9) (its displays run (1)-(48)). Write "(7.9)--(7.10) of \cite{HY26}". (b) In
Section 2 "before its (38)" is true but points at the sentence that quotes the
step; the step is performed in Lemma 6.1 of the companion. Write "in its
Lemma~6.1".

**M5. Lower bounds and limits left implicit; unchecked results in the article's
own voice.** (J2, P3, P12) Theorem 1.1 of the source is a liminf as Q -> infinity
of a ratio, bounded below. "gives the weighted proportion 0.9322 - eps", "his
certified proportion is" and "hence the proportions 0.7382 and 0.7224" omit "at
least" and the limit (scope-word watchlist of the prose contract). Separately,
Section 2 says the other theorems "were not checked here", while Section 9
states the consequences of Theorem 1.4(c) and Corollary 1.5 in the indicative.
Proposed for Section 2: "gives, for $\eta \le \eta_0(\varepsilon)$ and
$Q \to \infty$, a weighted proportion at least $0.9322 - \varepsilon$". Proposed
for Section 9: "his Theorem~1.4(c) and Corollary~1.5 take $C \le 4.175$ and
$C \le 5.5657$ from the classical large sieve and state the proportions at least
$0.7382$ and $0.7224$".

**M6. Unchanged text the two works leave incomplete.**

- Introduction, "Two classes of results are adjacent": "Averaged over all
  conductors up to Q, the asymptotic large sieve gives 56%-60.44%" is still
  true of that method, but it is the paragraph's whole account of the
  conductor-averaged class, and Corollary 1.5 of the source (0.7224, dyadic
  conductors, weights q/phi(q), polylogarithmic height included) and its
  Theorem 1.1 now belong to that class. Johns appears only in the Part II
  paragraph. Proposed clause after the citation of CIS2 and Sono: "; for
  weighted conductor ranges a pair-correlation route now gives more
  \cite{Johns26} (Section~\ref{sec:prior})".
- Section 8, closing paragraph: "The prime-side hypothesis $P(\lambda)$ of
  Section~\ref{sec:partII} remains open." True. A reader stopping there is not
  told that an unconditional bound no longer needs it. Proposed: append "; the
  paragraph of 15 November there records a route that does not use it".
- Section 2, note of 25 August: "Hua and Yang had it under independent check at
  the time of this deposit." In a version dated 15 November "this deposit" reads
  as the present one. Proposed: "at the time of the deposit of 25 August".
- Nothing else found under "Hua", "HY26", "extension", "Remark 7.2",
  "unconditional", "open", "sharpest", "Part II", "obstruction". "The
  strip-conditional theorem is the sharpest formulation obtained by the present
  argument" remains true as scoped; the obstruction sentences were already
  confined to "the route analysed there".

**M7. "Code, data and provenance" names the audits of 2.4.2 and 2.4.7 and not
this one.** The sentence now reads "the audits of the versions since 2.4.2
(audit-242/, audit-247/)"; the audit of 2.5 is `audit-25/`. Add it, or the list
is short by the current version.

**M8. Rule 2 (say it once) in the new text.** Each of the following is now
stated more than once: the first-deposit date (abstract; Introduction; Section 2
three times: note of 25 August, the standalone sentence after it, note of
15 November); "arXiv date 18 August 2026" (abstract, Introduction twice,
Section 2, bibliography); "Theorem 1.1 follows from their theorem" (Introduction;
Section 2 twice); "the rank-trace inequality needs only an upper bound for the
second moment" (Introduction, Section 2 note of 4 September, Section 9); the
involution attribution (Introduction twice in one paragraph, Section 2 twice);
0.9322 (abstract, Section 2, Section 9 twice) and 0.7224 (Section 2, Section 9).
The Introduction can carry the pointer and Section 2 the dates; Section 9 can
drop the numbers Section 2 already gives or the reverse.

### TASTE

- T1. Section 2: "precedes that date in turn". The nearest antecedent of "that
  date" is 19 August; the intended one is the arXiv date. Write "precedes the
  arXiv date of \cite{HY26b}".
- T2. "his certified proportion" (Section 9) revives "certificate", which the
  prose contract replaces by the estimate itself; "Section 9 states the relation
  to Part II" and "Section 2 dates these developments" are signposts.
- T3. "the weights $u^{-2}$" in Section 9 stands for w(u) = u^{-2} on [eta, 1]
  with character weights Q^2/(q phi(q)); "the weights of its Theorem 1.1" is
  exact.
- T4. Introduction: version 2 of HY26 also covers every (log q)^A with A > 1
  (indeed A > -1); the sentence gives that only to the companion. In the same
  paragraph "(log Q)^{1+eta}/Q" uses Q = log q without saying so, and the next
  paragraph uses Q for the conductor bound (present since 2.4.8).
- T5. The companion's public announcement date is not in the article. The
  source clone's `refs.bib` carries the comment "Submitted 18 Aug 2026 and
  announced in the math.NT listing of Thu 24 Sep 2026". If confirmed against
  the arXiv listing, "announced 24 September 2026" would explain "the versions
  through 2.4.8 do not cite it" better than "an identifier of September 2026".

## 3. Not verified, and why

1. The proofs of either Hua-Yang paper and the written proofs of Johns (Lemmas
   5.6, 5.7, Propositions 6.21 and 6.24, Theorems 5.16 and 1.4(c), Corollary
   1.5). Statements and the location of each step were read; no step was
   checked. The extremal constants were recomputed in floating point only, not
   in exact arithmetic.
2. The project's Lean rebuild and audit of the Johns formalization (J8). The
   directory and its logs exist; nothing was re-run. Nothing from the clone was
   executed.
3. The Zenodo publication date of the Johns record. It is inferred from the
   clone's commit of 30 September 2026 that adds the DOI; Zenodo was not
   queried.
4. The arXiv announcement date of 2609.27808 (T5). The API returns the
   submission timestamp only.
5. The hour of the first deposit of this article. It is taken from WORKLOG
   (17 August, about 15:50 local time); Zenodo was not queried.
6. "Developed independently" (A2, I9). It rests on WORKLOG alone.
7. The PDFs were not built; that `\cite{HY26b}` and `\cite{Johns26}` resolve
   was checked by the presence of the two `\bibitem`s and by the consistency
   checker only.
8. The review package was read only at its stamps, its new scope note and the
   passages that mention Part II or Hua-Yang.
9. The recomputation script could not be run with `python3 -I` (numpy is in the
   user site directory, which `-I` hides). It reads no third-party file and was
   run from a directory holding only that script.

## 4. Second pass (revised batch)

Sun 15 November 2026, 18:22 CET. Object: the revised working tree,
`git diff HEAD -- latex/`, byte-identical to
`scratchpad/v25/batch-25-final.diff`. Sources and tags as in Section 0.
Additional evidence for this pass: HY2 Section 3 (Selberg (3.3), Theorem 3.3),
Section 9 (Lemma 9.1, Proposition 9.2) and Section 12; HY1 abstract, l.91-97,
(2.6), Section 7.2, Lemma 8.2, Section 11; arXiv API for 2608.13637 (current
version is v2, updated 2026-08-19T18:17:52Z). Mechanical gates re-run on the
revised tree: `math_freeze_check.py` 114 old, 115 new, PASS;
`check_consistency.py` PASS, 0 failures, 41 warnings.

Verdict in one line: no FATAL; one SERIOUS, in the rewritten Introduction
paragraph (what the Gevrey window does in version 2, and what lowers its floor);
one MINOR; three TASTE. S1, S2, M1-M7, T1 and T3 of the first pass are closed.

A correction to the first pass comes with the SERIOUS finding. Row I5 of
Section 1 gave CORRECT to "which carry the height range down to
$(\log Q)^{1+\eta}/Q$" on the strength of the introduction of HY2 and of the
companion's description of it. Section 12 of HY2, which is the place that says
what sets the floor, was not read against that clause. The clause was already
in 2.4.8; the rewrite made it more specific and added a second clause that
points the same wrong way.

### 4.1 Verdicts on the revised sentences

Abstract and Introduction.

| # | Revised sentence (abridged) | Verdict | Source location and quotation |
|---|---|---|---|
| 2A1 | ... in the second version of arXiv:2608.16034 (24 August 2026), whose first version, at shrinking height, is of 17 August 2026; the proof given here, at polylogarithmic height, was developed independently and first deposited on 17 August 2026 | C | arXiv API (v1 2026-08-17T03:01:23Z); HY1 abstract "I = (Q^{-alpha}, 2Q^{-alpha}]", Q = log q; WL l.2145 |
| 2I0 | for weighted conductor ranges a pair-correlation route now gives more [Johns26] | C | J Section 8.7: "the certificate bounds simple critical zeros through a pair-correlation functional"; J Thm 1.1 (0.9322 - eps), Cor. 1.5 (0.7224) against 56%-60.44% |
| 2I1 | The first version of HY26 (17 August 2026) is at shrinking height, T = (log q)^{-alpha} with 0 < alpha < 1 | C | HY1 abstract and Section 1: "Fix 0 < alpha < 1 ... Q = log q, T = Q^{-alpha}, I = (T, 2T]" |
| 2I2 | Its second version (24 August 2026) and HY26b (arXiv date 18 August 2026) each cover every T = (log q)^A with A > 1, and so this window | C | HY2 Remark 2.2; HYb Cor. 2.3 |
| 2I3 | Their architecture is the one used here: a finite compression of the explicit formula, exact character orthogonality below the modulus, and a rank-trace certificate, with a Gevrey taper at growing height | I in its last clause | True of HYb and of the upper range of HY2. But in HY2 the Gevrey window is fixed for the whole range (2.6) and does its distinctive work at the lower end: abstract, "A quantitative Fourier-Laplace estimate gives uniform trace-norm control of the exterior zeros at the lower end of the stated range"; Section 12: "The Gevrey estimate removes the fixed-power requirement TQ >= Q^eta that would result from a direct polynomial-decay argument". See R1 |
| 2I4 | Their bound for the class nm = 1 (mod q), (7.9)-(7.10) of HY26 in both of its versions, is the involution argument that Lemma 4.4 has used since 5 September 2026 in place of a weaker count | C | HY1 Section 7.2 (extraction l.1188-1208) and HY2 Section 7.2 carry the same two displays under the same numbers: "Inversion modulo q, restricted to [2, X], is a partial permutation; therefore Cauchy-Schwarz gives (7.10)". WL l.4022 (5 September) |
| 2I5 | In HY26 they add Selberg's family-averaged argument estimate and the Hiary-Zhao zero-density estimate, for the counting denominator and a good-bad character decomposition, which carry the height range of the second version down to (log log q)^{1+eta}/log q | the floor as written C; the roles of the two inputs C; the causal clause I | Floor: HY2 Section 1 writes it in exactly this form. Roles: HY2 (3.3)-(3.4) (Selberg's Theorem 8 gives the denominator), Theorem 3.3 and Lemma 3.4 (exceptional characters). Causal clause: both inputs are already in version 1 (HY1 l.91-97: "the Hiary-Zhao ... Selberg's argument estimates underlie part of the low-height theory"; HY1 Theorem 3.3, Corollary 3.5), whose floor is (log q)^{-alpha}. What moves the floor in version 2 is the Gevrey estimate: HY2 Lemma 9.1 with s = 1 + eta/2, Proposition 9.2, and the sentence of Section 12 quoted in 2I3. See R1 |
| 2I6 | HY26b works at growing height with a localization theorem in trace and nuclear norm and without the zero-density input | C | as I6 of Section 1 |
| 2I7 | Both add a variational step for the constant | C | HY1 and HY2 Section 11; HYb Prop. 5.4 |
| 2I8 | The second version of HY26 and HY26b each contain Theorem 1.1 as a statement | C | as I8 of Section 1; version 1 is rightly excluded |
| 2I9 | The proof given here was developed independently and first deposited on 17 August 2026, some hours after the first version of HY26 and before the arXiv date of HY26b and the second version of HY26 | C | 03:01 UTC against about 13:50 UTC (WL l.2145, l.2868); arXiv API |
| 2I12 | Johns has since proved unconditional bounds in a weighted conductor-averaged family | C | J Thm 1.1 |

Section 2.

| # | Revised sentence (abridged) | Verdict | Source location and quotation |
|---|---|---|---|
| 2N0 | (note of 25 August) Hua and Yang had it under independent check at the date of this note | own act; unambiguous now | |
| 2N7 | for the class nm = 1 (mod q) the proof of its Lemma 6.1 uses that inversion modulo q is an involution | C | HYb l.1037-1042 |
| 2N11 | The first deposit of this article, of 17 August 2026, precedes the arXiv date of HY26b | C | WL l.2145; arXiv API |
| 2N12 | Version 1 of HY26 was posted on 17 August 2026 at 03:01 UTC, some hours before that deposit | C | arXiv API; WL |
| 2N13 | It treats the heights (log q)^{-alpha}, 0 < alpha < 1, without a Gevrey taper | C | HY1 abstract "a finite smooth Gabor compression"; (2.6) "psi in C_c^infinity((-1/2, 1/2))"; Section 11 "even cutoffs eta_n in C_c^infinity"; no occurrence of "Gevrey" in HY1 |
| 2N14 | and already contains the compression, the orthogonality step with (7.9)-(7.10), the rank-trace inequality and the variational step | C | HY1 abstract; Section 7.2; Lemma 8.2 "Rank-trace inequality"; Section 11 "Proof of the main theorem: variational optimization", Proposition 11.1 |
| 2J2 | its Theorem 1.1 gives, for eta <= eta_0(eps) and Q -> infinity, a weighted proportion at least 0.9322 - eps | C | J Thm 1.1 |
| 2J3 | Its Theorem 1.4 covers (log Q)^{a_0} <= T <= Q^{kappa_1} with a constant depending on kappa = log T/log Q that tends to the Montgomery-Taylor value as kappa -> infinity | C for all three parts | J (1.4): support (2+kappa)/(1+kappa) -> 1; p(1; F_C) = p(1; F_1) since F_C = F_1 on [0, 1]; J l.168 |

The paragraph before the methodology section: "remains open; the paragraph of
15 November there records a route to unconditional bounds that does not use
it": C (J Remark 3.5).

Section 9.

| # | Revised sentence (abridged) | Verdict | Source location and quotation |
|---|---|---|---|
| 2P1a | Johns proves unconditional bounds by a route of this type, in a family with other weights | C | J (1.1)-(1.2) against the weights (1 - q/Q)^2 of the remark |
| 2P1b | the proportions of Remark 7.2 of AF26 for the weights (1 - q/Q)^2 remain without a published proof | U as a general statement | What the sources give: J Section 8.6, "gives no details ... we do not pursue the comparison further"; J l.208, a search through 28 September 2026; arXiv API today, AF26 still at version 2. None of this shows that no proof exists anywhere on 15 November. See R2 |
| 2P3 | With a nondecreasing majorant F on [0, lambda], the proportion he obtains in the limit Q -> infinity is at least [display] | C | J (1.5), Proposition 5.13, Theorems 5.16 and 9.20 |
| 2P8 | this changes the character sums of the family at heights \|t\| <= 3T by O(Q^{-A}) and lowers the mean square of the coefficients from log n to about log Q (his Lemmas 5.6 and 5.7) | C | PDF numbering: Lemma 5.6 (B1: invisibility), Lemma 5.7 (B2: flattened norm) |
| 2P10a | A large sieve inequality with constant C is then proved, on intervals of at most Q^{2-eps} integers, for a positive semidefinite Toeplitz form that dominates the weighted family form on the integers free of prime factors up to Q; the flattened coefficients enter through that form (his Propositions 6.21 and 6.24) | C | J Lemma 6.17: "y* Delta y <= y* T^natural y for y supported on Q-rough integers"; Prop. 6.21 "uniformly over intervals I with K <= Q^{2-eps} integers, lambda_max(T^natural_I) <= (C_T^+(w) + theta'_Q) H"; Prop. 6.24 (sharp time-integrated majorant; band device) |
| 2P10b | For the weights of his Theorem 1.1, C -> 1 as eta -> 0 (his Lemma 6.22), and in that limit there is no constant loss | C | J Lemma 6.22 |
| 2P10c | For the family form on all vectors the constant he proves in that limit is 1.2688, which gives 0.8859 (his Theorem 1.2) | C | J Cor. 6.8 (LS(C_G R_w)), Lemma 6.10 (R_w -> 1), Thm 1.2: "C_G = 6/(pi^2 E) = 1.2687739 ... p(C_G) >= 0.885912" |
| 2P11 | No zero-free-strip input is used | C | J Section 1.4(5) |
| 2P12 | For the weight 1_{[eta,1]} with eta <= 0.0146 and for the dyadic weight 1_{[1/2,1]}, his Theorem 1.4(c) and Corollary 1.5 take C <= 4.175 and C <= 5.5657 from the classical large sieve and state proportions at least 0.7382 at polylogarithmic height and at least 0.7224 uniformly for (log Q)^{a_0} <= T <= Q^3 | C | J l.144; table after Thm 1.4: column F_{4.175}, rows kappa = 0, 1/4 (0.738253, 0.738255), "The row kappa = 0 is the polylogarithmic range"; Cor. 1.5: "uniformly for l^{a_0} <= T <= Q^kappa ... at least 0.7224 - o(1) for kappa = 3" (table: 0.722416). The source's row kappa = 2 (0.738246) would allow "for T <= Q^2"; the narrower statement is safe |
| 2P14 | for the weights of his Theorem 1.1 the unconditional bound exceeds its limiting value 11/12 | C | J Thm 1.1 |

Unchanged since the first pass and still CORRECT: A4, N1-N6, N8-N10, J1, J5-J9,
P2, P4-P7, P9, P13, B1, B2, R1, R2. "Code, data and provenance" now names
`audit-25/` (M7 closed).

### 4.2 Remaining findings

**SERIOUS**

**R1. Introduction: the Gevrey window of version 2 is placed "at growing
height", and the floor of version 2 is credited to two inputs that version 1
already has.** (2I3, 2I5)

Now that the paragraph names version 1 with its floor $(\log q)^{-\alpha}$, the
reader compares the two floors and is told that Selberg's estimate and the
Hiary-Zhao estimate "carry the height range of the second version down to
$(\log\log q)^{1+\eta}/\log q$". Both are in version 1. By the source's own
account the step from $TQ \ge Q^{\eta}$ to $TQ \ge (\log Q)^{1+\eta}$ (with
$Q = \log q$) is the Gevrey estimate: Lemma 9.1 gives the decay
$\exp[-c\{L\,\mathrm{dist}(r,J)\}^{1/s}]$ with $s = 1 + \eta/2$, Proposition 9.2
uses it for every good character, and Section 12 says "The Gevrey estimate
removes the fixed-power requirement $TQ \ge Q^{\eta}$ that would result from a
direct polynomial-decay argument". The exponent $1+\eta$ of the floor is tied to
$s$ there ("$H^{1/s} \ge (\log Q)^{(1+\eta)/(1+\eta/2)}$, whose exponent is
strictly larger than one"). The clause "with a Gevrey taper at growing height"
then tells the reader the opposite of what version 2 does with it. The two
family inputs are what make shrinking height accessible at all (the denominator
when $TQ$ is small; the deletion of characters with zeros far from the line,
where no buffer of length $o(T)$ is available); they do not set the floor of
version 2.

Proposed replacement for the two sentences:

> Their architecture is the one used here: a finite compression of the explicit
> formula, exact character orthogonality below the modulus, and a rank--trace
> certificate; the second version of \cite{HY26} and \cite{HY26b} take the
> window in a Gevrey class.

> In both versions of \cite{HY26} they add Selberg's family-averaged argument
> estimate and the Hiary--Zhao zero-density estimate, for the counting
> denominator and a good--bad character decomposition, which give access to
> shrinking height; in the second version the Gevrey decay of the window lowers
> the floor from $(\log q)^{-\alpha}$ to $(\log\log q)^{1+\eta}/\log q$ and
> serves the polylogarithmic range as well; \cite{HY26b} works at growing
> height with a localization theorem in trace and nuclear norm and without the
> zero-density input.

**MINOR**

**R2. Section 9: "remain without a published proof" is a statement about
everything published.** (2P1b) The sources support two narrower facts: the
remark itself gives no proof (AF26 version 2, still the current version on
arXiv today), and Johns does not prove it (his Section 8.6). Proposed:

> ... in a family with other weights (Section~\ref{sec:prior}); the proportions
> of Remark~7.2 of \cite{AF26} for the weights $(1 - q/Q)^2$ are stated there
> without proof and are not among his results (his Section~8.6).

**TASTE**

- R3. Abstract: the two dates "17 August 2026" stand side by side with no
  order. The Introduction gives it ("some hours after"). If the abstract is to
  stand alone, "whose first version, at shrinking height, is of the same day,
  some hours earlier" does it.
- R4. Section 9: "state proportions at least 0.7382 ... and at least 0.7224"
  drops the source's "$- o(1)$". It is harmless here because the certified
  values are 0.738253 and 0.722416, above the rounded figures, and the limit
  $Q \to \infty$ is named for the display earlier in the paragraph.
- R5. Rule 2, residue of M8: the first-deposit date is still given five times
  (abstract, Introduction, Section 2 three times) and "arXiv date 18 August
  2026" five times; "(7.9)-(7.10)" is attributed in the Introduction and twice
  in Section 2. The dates in Section 2 are the record; the others could point
  to it. "Section 2 dates these developments" (T2) stands.

### 4.3 Status of the first-pass findings

| Finding | Status |
|---|---|
| S1 | closed (2P10a-c) |
| S2 | closed (2A1, 2I1, 2I9, 2N12-2N14) |
| M1 | closed, with R2 on its second clause |
| M2, M3, M4, M5, M6, M7 | closed |
| M8 | reduced; residue R5 |
| T1, T3, T4 | closed |
| T2 | partly; "certified proportion" is gone |
| T5 | not adopted; nothing in the text depends on it |
| I5 of Section 1 | verdict withdrawn; superseded by R1 |

### 4.4 Not verified in this pass

1. The proofs of Lemma 9.1 and Proposition 9.2 of HY2 and of Theorem 3.3 as
   used; their statements and Section 12's account of them were read.
2. Whether a proof of the proportions of Remark 7.2 of AF26 exists outside
   arXiv:2608.13637 and the Johns paper (R2).
3. Everything listed in Section 3 remains unverified; the PDFs were not built,
   and the review package, unchanged since the first pass, was not re-read.
4. `CHANGES-25.md` and the other files of `audit-25/` were not checked against
   the revised text.
