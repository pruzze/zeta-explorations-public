# Second reading of `dsouza-assessment/README.md`

Written 17 November 2026, 23:17 CET (clock read with `date` before writing),
by a second reader who did not write the assessment, working alone, with the
brief to assume errors and find them. Checked against the TeX of
github.com/Oliverds321/simple-zeros at tag `v1.0`, commit
`c8fee8e21ad93b3504b215d6a6098b96cb7a0cea` (clone in the scratchpad,
`git rev-parse HEAD` verified), against a fresh clone of the predecessor
`Oliverds321/RH-72` (read only), against the two journal PDFs the first reader
downloaded (sha256 prefixes `f6e9038a` and `c1969cbf` verified), and against
our own files named in the assessment. Nothing from the clones was built or
run. Own scripts: `scratchpad/dsouza/review2/constants2.py` (sympy, exact
rationals, two-dimensional integration, not the first reader's
autocorrelation route) and `scratchpad/dsouza/review2/sorry_scan2.py` (own
comment stripper, declaration attribution and name closure); logs beside
them.

## Verdict

The assessment is accurate on the mathematics it reports. Every number I
recomputed agrees to all printed digits; the two theorem statements, the two
density hypotheses, the Lean greps, the sorry census and the dates are
confirmed. I found no claim that is wrong about the preprint. The findings
below are about our own text and about the strength of some conclusions:
(1) the "outdated" verdict on `family-theorem.tex` lines 2098--2104 is
overstated, because that paragraph is explicitly scoped to "the route
analysed there" and the paragraph added on 15 November a few lines later
already says that an upper bound suffices and P(lambda) is not required;
(2) "for lambda < 5/3 his Theorem K gives the pure kernel" is an inference,
not a theorem of the source: Theorem K is stated only for alpha' < lambda,
with the kernel C beyond alpha', and the source has no design at any other
bandwidth; Section 3(b) says so, Section 8 states it more flatly than the
evidence allows; (3) in Section 8 item 1 the constant 0.7212 is attached to
the 17 August commit, whose text claims 0.72128; the certified 0.7212 is the
later revision's; and the predecessor's own first abstract flagged its use
of H1--H6 at bandwidth above 1 as resting on a "file-level audit", which
"earliest written proof" should carry. None of this changes the assessment's
conclusions for us; items (1)--(3) should be corrected before Section 8 is
acted on.

## 1. The two theorem statements -- CONFIRMED

Read against `papers/family/s1_intro.tex` lines 4--33 (not the abstract) and
against `comparator/Challenge/FollowUpFamily.lean` and
`comparator/ChallengeDeps/FollowUpFamily.lean`.

- Family: primitive characters of modulus 1 < q <= Q, weight 1. TeX line 4;
  Lean `modQle Q = Finset.Icc 2 Q`, `primChars` through `IsPrimitive`.
- Counts: N_chi(T_1,T_2) over 0 < beta < 1, T_1 < gamma <= T_2, with
  multiplicity; N^s_{0,chi} the simple ones with beta = 1/2. TeX lines 4--6;
  Lean `IsNtZero`, `zmult = analyticOrderAt`, `Nwin` as `finsum`, `N0sWin` as
  `ncard` of the intersection with {Re = 1/2} and {zmult = 1}.
- Height: T = (log Q)^{r_0+eps}, r_0 >= 3, eps > 0 fixed, one T per Q
  (line 9; Lean `twin`). "Any fixed A > 3" in the assessment's own-notation
  column is a correct paraphrase.
- Thm 1.1: Q_0, c > 0 depending on r_0, eps; every integer Q >= Q_0;
  constant 0.7235, error c log log Q / log Q; no hypothesis. Lines 15--20;
  Lean `family_simple_on_line_killed (r eps) (hr : 3 <= r) (heps : 0 < eps)`.
- Thm 1.2: (J) and (M) assumed; 0 < theta < 503/1994; Q_0, c depending on
  r_0, eps, theta; constant 0.9059137927, error c (log Q)^{-theta}. Lines
  26--33; Lean `family_simple_on_line_shell (hD : ZeroDensityInput) ...
  (htheta' : theta < 503/1994)`.
- (J), (M) as rendered in Section 1 of the assessment match
  `s4_shell.tex` lines 437--444 and the Lean `JutilaHybrid`,
  `MontgomeryHybrid` (Q >= 1 and the existential A, C are as the assessment
  says). The assessment omits "R >= 1" from (M); the TeX has it. Cosmetic.
- "Not claimed" list: `s1_intro.tex` lines 96--113 (its §1.3). Confirmed.
- The Lean statements use `finsum` and `ncard`, which are 0 on infinite
  sets; the assessment's remark that the zero sets are finite is the right
  one, and is a mathematical fact, not something the trusted file proves.

## 2. (J), (M) as published; Theorem 1.1 hypothesis-free -- CONFIRMED, one addition

- Jutila, Math. Scand. 41 (1977), p. 46, read in the PDF: R(alpha,T) =
  {alpha <= sigma <= 1, |t| <= T}; N(alpha,T,chi) "the number of zeros" in
  it (multiplicity not mentioned); N* over q <= Q, primitive characters;
  Theorem 1: for 4/5 <= alpha <= 1, T >= 1, N*(alpha,T,Q) <<_eps
  (Q^2 T)^{(2+eps)(1-alpha)}; the constants "depend on eps". No range of Q
  printed. Exactly as the assessment reports.
- Bombieri, Astérisque 18, 2nd ed., p. 77, read in the PDF (pdf page 78):
  Théorème 20 prints Sum_{q<=Q} Sum*_{chi mod q} N(alpha,T;chi) <<
  (TQ^2)^{3(1-alpha)/(2-alpha)} (log TQ)^A with no range of alpha or T in
  the statement; "A = 19" appears at the end of the proof (text layer, pdf
  page 81). Confirmed. (The sentence before the theorem reads "vraie pour
  5/6 <= alpha <= 1 et c(alpha) <= 12/5", which concerns the density
  hypothesis, not Théorème 20.) The definition on p. 76 with T >= 2 I did
  not view; the first reader did.
- The Lean `MontgomeryHybrid` quantifies A existentially and the constant
  absolutely, `JutilaHybrid` lets the constant depend on eps: both are
  implied by the printed statements. Confirmed. Neither Prop is vacuous.
- Theorem 1.1's inputs: the table in Section 2 matches `s2_setting.tex`
  §2.2 (H1--H6 "each a theorem of the Lean artifact") and `s3_lemmaK.tex`
  (Gallagher 1967 form Q^2 + pi N; Montgomery 1978 Lemma 1; MV §9.1,
  Thm 9.7, (3.18); PNT in the o(y (log y)^{-A}) form; Mertens with
  log 4 + 4). Confirmed.
- Static reading of the tree (own scan): no `axiom` declaration outside a
  doc comment (the two hits are inside the `/- ... -/` block of
  `Zeta23/FromPNTPlus/Tactic/AdditiveCombination.lean`, lines 183--184,
  closed by `-/` at line 190); AF's hypothesis boundary is the structure
  `PaperInputs` (`Zeta23/Hypotheses.lean` line 15), discharged for zeta in
  `Zeta23/Final.lean` line 291 (`paperInputs_zeta`); the headline
  `theorem_one_prime_design` (`ZetaShell/LemmaK/LK_KT_Headline.lean` line
  61) takes only `r eps hr heps`. Nothing of hypothesis type reaches it as
  far as a static reading can see.
- Addition the assessment should make. The predecessor at the commit the
  family paper cites (`d6df61c`, its §"Formalization", lines 1200--1211 of
  the TeX) says that its six headline Lean theorems depend on one `sorry`,
  the sharp large-sieve constant (`l2_concentration_exists`,
  `ZetaQ/Sieve.lean`). That declaration is still in the released tree with
  its `sorry`, and `ZetaQ.Budget.theorem_one`, `theorem_one_generic`,
  `corollary_two_dyadic` still reach it (own name closure; the census does
  not list ZetaQ). The release's clean versions are
  `theorem_one_generic_proved'` and `corollary_two_dyadic_proved'`
  (`ZetaQ/Margin.lean` lines 1215, 1244), proved through Gallagher's form,
  as Appendix B item 1 of the family paper says. Neither headline of the
  family paper reaches the sorried declaration. So: the import from the
  predecessor was conditional in Lean (never on paper) at the time of the
  predecessor, and is not in the release. Section 2's row "re-proved in
  Lean by the source's account" is true but hides this history; propose
  adding one sentence.

## 3. The constants and the kernels -- CONFIRMED

Own recomputation (`constants2.py`, exact rationals, 2-D integration of
P(x)P(y)k(x-y) over the polygon pieces, independent of the first reader's
code; inputs: `s6_cert.tex` for S53-L75 and D53-L75, `ZetaQ/ZoneData.lean`
line 67 for the design profile, `ZetaQ/HFrob.lean` line 100 for lambda*):

| quantity | assessment | own |
|---|---|---|
| 2 - B^K_{C+}(v_d) | 0.7235110849460358 | 0.7235110849460358; >= 0.7235+1.1e-5 true, +1.2e-5 false |
| same profile, kernel C|alpha| | 0.7212536292004 | 0.7212536292004 |
| same profile, min(|alpha|,1) | 0.7582 | 0.7582203516 |
| 2 - B_{alpha'}(v_p), S53-L75 | 0.9059137927378622, slack 3.786e-11 | 0.9059137927378622, slack 3.7862e-11; claim + 1e-10 fails |
| a, b, p(lambda/2) | 0.750000200001, 0.62397885, 0.1967635181 | same |
| psi_{v_p}(1) | 0.2205333844 | 0.2205333844 |
| (3 - B)/2 | 0.9529568963 | 0.9529568963 |
| same profile, pure kernel | 0.9148100 | 0.9148099606 |
| D53-L75 | 0.9031776196917822 | 0.9031776196917822 |
| C+ - pi^4/18 | 1.4443e-9 | 1.4443e-9 |
| c, theta, bulk margin, saving at 4/5 | 3988/2497, 503/1994, 9/2497, 9/12485 | same |
| p' zero-free on (0, lambda/2] | Sturm | sympy `count_roots` = 0; p'(lambda/2) < 0 |

Kernels against the TeX: Theorem 1.1 consumes B^K_C of `s3_lemmaK.tex`
eq. (BK): |alpha| on [0,1], C on (1,lambda], the zone-edge strip at C|alpha|
absorbed in the error; this is Johns's F_C with C = pi^4/18 (C+ in the
certificate). Theorem 1.2 consumes k_{alpha'} of `s6_cert.tex` lines 4--5:
|alpha|, then 1 on (1, 2497/1500], then C+ on (2497/1500, 191/100];
Theorem K (`s4_shell.tex` lines 551--565) gives exactly this weight. Both
as the assessment says.

Closed form p(beta) of `extremal-note/extremal-note.tex` eq. (p), evaluated
with mpmath from the printed formula: p(1) = 0.672500703679,
p(12/11) = 0.72748512865, p(lambda*) = 0.797476233553,
p(2497/1500) = 0.894687326732, p(5/3) = 0.894985699754,
p(1.91) = 0.924238330408, p(2) = 0.932282623935; p(1) and p(2) agree with
eq. (ends). All of the assessment's quoted values are confirmed; the
orderings "0.9059 between p(alpha') and p(1.91)", "0.7235 between p(1) and
p(12/11)", "0.9148 < p(1.91)", "0.7582 < p(lambda*)" hold.

Flat-profile identity H_2(lambda) = 1 - 1/(3 lambda^2): verified exactly
from the functional at lambda = 5/3, 191/100, 2 (22/25, 99443/109443,
11/12).

Not recomputed: the step-function optima (floating point, "evidence only"
in the assessment; I did not run a search of my own).

## 4. Section 8, consequences for us -- CONFIRMED in substance, two points OVERSTATED

The `family-theorem.tex` and `part2-note.tex` line numbers in the assessment
are those of the working tree (uncommitted 2.5.1 state); I read them there.

(a) Lines 2098--2104, "an unconditional proof of that estimate would need
zero-free-strip input": OVERSTATED as "outdated". The sentence is scoped:
"along the route analysed there, sufficiency reduces to a power-saving L^2
estimate ... and an unconditional proof of that estimate would need
zero-free-strip input", followed by "The conductor-averaged route of
Remark 7.2 ... is not among the routes that analysis examined." And lines
2118--2125 (added 15 November) already say: "The inequality of Lemma
ranktrace needs an upper bound for the family second moment and not its
asymptotic, so P(lambda) is not required." So the text already says what
the assessment says it fails to say. What D'Souza adds, and what the text
does not yet say, is narrower and worth one sentence: in the unweighted
family the upper bound is obtained with constant 1 (not a large-sieve
constant) on 1 < |alpha| <= 5/3 - 1/500 from (J) and (M), with no zero-free
strip. Proposed wording for the assessment: replace "no longer a fair
description of what the certificate needs" by "correct as scoped; the
paragraph added on 15 November already notes that an upper bound suffices;
add that D'Souza obtains that upper bound with constant 1 below 5/3 from
density theorems alone".

(b) Lines 2178--2200 (Theorem S), "overtaken in value for lambda < 1.882":
CONFIRMED. H_2(lambda) = 1 - 1/(3 lambda^2) is the displayed formula of
Theorem S (line 2185). H_2(lambda) = 0.9059137927 at lambda = 1.882246;
H_2(1.882) = 0.905889 < 0.9059138 < H_2(1.883) = 0.905989. The Lean
statement of record carries (J), (M) as hypothesis, so "unconditional one
next door" should read "one next door conditional only on two published
theorems", as the assessment's own Section 2 puts it.

(c) "For lambda <= alpha' his Theorem K gives ... the pure kernel
min(|alpha|,1)" (Section 3(b)) and "for lambda < 5/3 the hypothesis is, on
this evidence, dispensable in the neighbouring family" (Section 8):
OVERSTATED. Theorem K (`s4_shell.tex` line 552) is stated for
1 < alpha' < 5/3 with alpha' < lambda and ramp width
w <= (lambda - alpha')L/8; its proof uses the lower bound
g(s) >= 6^{-4}(lambda - alpha')L/2 on |s| <= alpha' L + 2 (line 577) for
the transfer, which degenerates as alpha' -> lambda. A window of bandwidth
lambda <= alpha' is therefore outside the stated theorem; the extension
looks routine (the top edge where g = O(1) contributes O(1/L) relatively, as
in the killed zone), but the source states no such theorem and has no
design (moments, Gevrey gate, ends, existence) at any bandwidth other than
191/100 and lambda*. Section 3(b) says "not as a stated theorem ... this is
my inference"; Section 8 should say the same, and "dispensable" should be
"would be dispensable if the Shell route is run at that bandwidth, which the
source does not do".

(d) Lines 2160--2164 (the obstruction analysis "concerns the evaluation of
P(lambda), which this route avoids"): CONFIRMED as a recommendation; the
sentence is correct and can name both routes.

(e) `part2-note.tex` and `gevrey-family.md` §4n: CONFIRMED as a reading,
and correctly hedged. §4n (lines 1080--1097) closes the density route
because "the requirement of a power saving (Q^lambda terms against a
Q^{1-delta} budget) makes density + absolute values PRINCIPALLY
insufficient", with g(1) = lambda > 1 at sigma -> 1. D'Souza's Lemma 6d
and Theorem S normalise the zero sum at the 1-line (b_rho = N_0^{beta-1}),
ask only o(1) against T s_0, let a zero at sigma = 1 cost 1/log Q, and
control the number of such zeros by the log-free (J) with
c = 4 - 4/alpha' < 2. So the two analyses agree that a zero near 1 costs
the main-term order and differ only in what the assembly demands. Whether
our assembly's power-saving demand is intrinsic to the CLLR route (Lemma D,
SS_1 << Q^{1-delta'}) or a convenience is exactly what the assessment lists
under "could not decide"; I could not decide it either. The verdict quoted
at `part2-note.tex` lines 806--809 ("Any route that bounds the
small-conductor blocks in absolute value is quasi-RH-hard at every
lambda > 1") is the statement most directly at odds with Theorem K, which
bounds the rings r <= R_1 in mean square from density theorems below 5/3;
the assessment's list of lines should put that one first.

(f) Lines 129--134, 548--570, 599--617, 2154--2159, 413--435: read;
the assessment's characterisation of each is correct (the Johns paragraph
already carries 0.7382 and 0.7224 with C <= 4.175 and 5.5657; Corollary
"prime-conductor bridge" is the prime-modulus subfamily and is untouched).

(g) Section 8 item 1(i): INCORRECT in one detail, OVERSTATED in one.
The 17 August commit `9bd5d7d` (`paper/paper.md`, "Preprint 2026-08-17
(v0.7)") claims "at least 0.72128" ("72.128%" in the commit title); the
certified constant 0.7212, with P* = 0.7212835668 as the variational value,
is in the 25 August revision `d6df61c` (the pickaxe `git log -S'0.7212 '
-- paper` first hits `fcbd8b9`, 24 August). Propose "0.72128 claimed on
17 August, 0.7212 certified in the revision of 25 August". And the v0.7
abstract itself says the use of H1--H6 "at THIS paper's parameters
(bandwidth lambda > 1) rests on the file-level audit of §9, and the
re-parameterisation that would certify it mechanically is an open
obligation"; "the earliest written proof known to us" should carry that
caveat, or read "the earliest written argument". The date comparison with
AF's Remark 7.2 (arXiv v2, 19 August; title page 21 August per our note at
line 550) stands.

## 5. Section 6, dates -- CONFIRMED

From the fresh clone of RH-72 (167 commits, no tag; GitHub API: 0 tags,
0 releases) and the GitHub API:

| event | assessment | own |
|---|---|---|
| RH-72 created | 2026-08-17 23:05 | API `created_at` 2026-08-17T23:05:07Z; `ee09b04` "Initial commit" 2026-08-18T09:05:07+10:00 = 23:05:07Z |
| v0.7 | 23:14 | `9bd5d7d` author 23:14:52Z (committer 23:18:31Z); `paper/paper.md` dated 2026-08-17 |
| v0.8 | 01:29; TeX/PDF `1b27747` 02:58 | `25f6960` author 01:29:26Z (committer 02:08:03Z); `1b27747` 02:58:59Z |
| last revision | 2026-08-25 04:07 `d6df61c` | `d6df61c` 2026-08-25T14:07:51+10:00 = 04:07:51Z; `pushed_at` 04:11:29Z |
| simple-zeros created | 2026-10-03 07:52 | API 2026-10-03T07:52:21Z |
| family PDF | 11:31 | `CreationDate D:20261003113118Z`; sha256 `827dd13b...c429d` |
| release commit | 14:22 | `c8fee8e` author = committer 2026-10-03T14:22:05Z, "Claude"; `CITATION.cff` `date-released: 2026-10-03`, version 1.0.0; `.zenodo.json` version 1.0.0 |
| release published, last push | 2026-10-05 06:13 | API `published_at` = `pushed_at` = 2026-10-05T06:13:38Z; tag object is the commit (lightweight) |

Our side: WORKLOG line 2140 "17/8 ~15:50: ZENODO DEPOSIT PUBLISHED", line
4466 "17 August 13:50 UTC", lines 4676--4677 "record created
2026-08-17T13:53:11 UTC (API)". So "about 15:50 local time" is right
(CEST), and the predecessor's first commit (23:05/23:14 UTC) is nine hours
later. Hua--Yang v1 17 Aug 03:01 UTC (`hua-yang-assessment.md` line 119);
AF v2 19 August (`family-theorem.tex` line 550); Johns 30 September
(`johns-assessment/README.md` line 5). The priority sentence of the source
(`s1_intro.tex` lines 127--128) is confined to the unweighted family
1 < q <= Q, as the assessment says. The RELEASE_NOTES claims ("proof
completed in Lean on 3 October", "nothing had been published" before the
corrections) are at its lines 5 and 37--38. The "70 minutes on 4 CPUs" of
Section 8 item 4 is RELEASE_NOTES line 74.

## 6. Section 5, Lean -- CONFIRMED

Own greps over all `.lean` files of the tag (zsh needs the include pattern
quoted; the first attempt silently matched nothing, which is the kind of
error to watch for in such claims):

- `axiom` declarations: none outside the doc comment named in item 2.
- `native_decide`: 3 hits, all in comments (`ZetaShell/Cert/TR_Q.lean:3`,
  `ZetaShell/Cert/ShellCertQ.lean:15`, `Zeta23/PairCeiling/NumericCert.lean:23`).
- `opaque`/`implemented_by`/`extern`/`csimp`/`unsafe`: prose hits only,
  plus `unsafe def main` in `audit/DepAuditProofTerm.lean:110`.
- `set_option`: maxHeartbeats 1647, maxRecDepth 1493,
  backward.isDefEq.respectTransparency 33, linter options, one trace option.
- `decide +kernel` in ZetaShell: 29 occurrences.
- ZetaShell: 326 files under the directory plus `ZetaShell.lean` = 327;
  50,959 + 359 = 51,318 lines. Zeta23 319 files, ZetaQ 39.
- Mathlib pin `51e6992e...` in `lake-manifest.json`; the same in our
  `lean/ZetaGap/lake-manifest.json`. Johns's pin not re-checked here.
- Own sorry scanner (comments stripped, token attributed to the enclosing
  declaration): 29 declarations in ZetaShell (20 under `Skeleton/`, 4 in
  `Challenge.lean`, 2 in `Interfaces.lean`, 3 in `Top/HeadlineReduced.lean`),
  4 in ZetaQ (`Budget.lean` trace_row, frobenius_row, assembly_at_lamStar;
  `Sieve.lean` l2_concentration_exists), 3 in ZetaS, 0 in Zeta23, 49 in the
  comparator challenge files (by design). Identical to the assessment.
- Census `audit/followup/census_2026-10-03_1557.tsv`: 3,680 rows, of which
  1,744 ZetaShell and 1,936 ZetaS; 48 rows with `sorryAx`, 36 of them
  ZetaShell = the 29 above + shell_frame_qle_of_nodes, ce_tau_le,
  s3_arith_inner_pf, theorem_one_prime, s3_arith_of_split,
  shell_S53_dyadic_tree', shell_S53_qle_tree'. My own name closure over
  ZetaShell, ZetaQ and `comparator/Solution` flags exactly these seven plus
  the eight `_of_reduced`/`_reduced_of_arch` lemmas of `HeadlineReduced.lean`
  (census class A, mentions in `type_of%`) and two false positives of my
  own regex (names followed by a prime). Neither `theorem_one_prime_design`
  nor `shell_S53_qle_reduced` nor `thmK`, `shell_S`, `certS53`,
  `K2_shellZone`, `lemma2a`, `lemmaP`, `propZ_W`, `Z6d_counts_corr`,
  `AS_pointwise_corr`, `ring_le_primitive_corr`, `shell_frame_qle_of_K_noP`,
  `F1c_chain` is reached. The comparator `Solution/FollowUpFamily.lean`
  derives both trusted statements from those two by `rfl` bridges and
  `norm_num` on the constants, as the assessment says.
- The seven sha256 prefixes of Appendix A (`5bb7abc34ad3b557`,
  `6353961802d5fc7d`, `e4bb7a2ca9f41c53`, `d05d5949ca23b6f3`,
  `3cf2934de48e80cc`, `07f36f808a8c6f35`, `5cc2d104721ecafe`) are those of
  the files at the tag.
- The stale doc-string (`HeadlineReduced.lean` line 19, "K2_shellZone at the
  time of writing") is there; `ShellK/L10_K2_ShellZone.lean` exists and the
  census lists `K2_shellZone` without sorry.
- `4874cc0` is named in RELEASE_NOTES lines 7 and 84 as a commit of the
  unpublished development history. Confirmed.

As the assessment says, all of this is textual; none of it shows that the
files compile or what `#print axioms` would report.

## 7. Facts stated without showing how -- mostly CONFIRMED

- "Remark 7.2 ... weighted large sieve of constant 1.263... at bandwidth
  3/2": not in D'Souza's text (he gives only 0.811, 0.905, the weights and
  "a weighted large-sieve inequality and a Gevrey taper", `s1_intro.tex`
  lines 123--127); it is our own reading of AF v2 at `family-theorem.tex`
  lines 553--559. Source should be named.
- "Johns's Theorem 1.4(b),(c) and Corollary 1.5 (0.7382 and 0.7224 with
  C = 4.175 and 5.5657)": `johns-assessment/README.md` line 36 and
  `family-theorem.tex` lines 2154--2159. Confirmed.
- "The predecessor ... computes 0.9322826239 by Richardson extrapolation of a
  linear solve (`scripts/gate3_so16.py`)": the script exists in the RH-72
  clone, lines 3--5 and 25--28 say so; `§11` of the TeX (lines 1074--1100)
  has the cos(sqrt 2 t) bulk and the quartic edge zones. Confirmed.
- "λ* = 1.2507321515", "C = 5.4116": `ZetaQ/HFrob.lean` line 100 gives
  lambda*/2 = 2501464303/4000000000; pi^4/18 = 5.41161... Confirmed.
- "the third family (1 - q/Q)^2 q/phi(q) in `Skeleton/A2P_LineProfile.lean`,
  `Fam.weighted`": lines 11, 42--59 of that file; its header says the
  relevant parts are sorry-free, and the census lists `lemmaP` clean. Note
  the file lives under `Skeleton/`, where the open statements are; the
  assessment's "proves" rests on the census and on the file header, not on
  a build.
- "`extremal-note` lines 625--627 say 'in part'": they do (lines 624--627).
- Part I height "(log q)^{2+eps_0}" and the density "about 1/log Q" of the
  prime moduli in the family: not re-checked (the latter is of the right
  order: about 2.7/log Q).
- Section 7 item 6, "margin 2e-7": a - 3/4 = 2.000e-7 exactly as computed.

## Not checked

- The predecessor's §§4--10 and its Lean library `ZetaQ` beyond the sorry
  scan; the in-zone rows at lambda = 1.91 (`s2_setting.tex` §2.5 is a
  re-examination by the source, not a proof).
- Lemma 2(a), Lemma P, Proposition Z, Theorem S line by line; I read
  Theorem K's statement and proof for item 4(c) only, and the assessment's
  own line-by-line claims of Section 7 (K.1--K.5, Lemma 1, Lemma 3, the
  assembly) were not repeated.
- Bombieri's definition page (p. 76, T >= 2); Huxley--Jutila; Montgomery
  1969; Tao 2010; Gallagher 1970.
- The step-function optima of Section 4 and the "variational" values of the
  source.
- Whether the design layer of §5 holds at the point used.
- The page count of `main.pdf` (object streams; not extracted).
- Johns's Mathlib pin.
- Whether the power-saving demand of Lemma D is intrinsic to the CLLR
  route (item 4(e)); whether the Shell route runs for the CLLR weights.
- Anything that needs a build: `#print axioms`, the kernel replay, the
  comparator.
