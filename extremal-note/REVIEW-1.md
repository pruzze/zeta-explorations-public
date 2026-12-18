# REVIEW-1: hostile referee report on `extremal-note.tex`

Date: 16 November 2026. Object: `extremal-note/extremal-note.tex` (635 lines,
file time 07:53, uncommitted). Line numbers refer to that file.
Referee scripts and logs (independent of `scripts/closed_form_check.py`,
which was not used):
`/private/tmp/claude-501/-Users-pruzze-Dev-zeta-explorations/cccc8fef-d683-4dab-ab8c-84e4a374968f/scratchpad/verify-note/`
(`closed_form.py`, `independent.py`, `prop3.py`, each with a `.log`).

## Verdicts

1. **Theorem 1 and its proof: SURVIVES.** No false claim and no gap in the
   proof was found. Every step was re-derived by hand; formula, minimiser,
   positivity and constancy of A f were confirmed numerically at 18 supports,
   and the value of M(beta) was reproduced at 14 supports by two methods that
   do not use the closed form (agreement 1e-12 or better).
2. **Citations of Johns: one wrong equation number** (finding 1); otherwise
   every reference matches the PDF text. His p(lambda-bar; F_1) of (1.5) is
   2 - M(beta) up to a translation and his evenness constraint, and the draft
   says exactly that and disposes of evenness correctly.
3. **Proposition "3" (compiled number: 4) and Section 4: FOLLOWS** from
   Johns's statements as he states them, via the truncation w_eta (the
   untruncated (1-t)_+^2 is not admissible; the draft does not apply his
   results to it). All constants recomputed and confirmed. The list of
   assumed statements is incomplete (finding 3).
4. **Citations of Ye and Sono: correct**, except one word attributed to Ye's
   Theorem 3.1 that is not in it (finding 2).

**Statement I am prepared to stand behind:** for every beta in [1,2], the
function f_beta of (3)-(5) is strictly positive on [0,beta], f_beta / int
f_beta is the unique minimiser of Q among ALL real L^2 functions supported in
[0,beta] with integral 1 (signed ones included, hence also among the
nonnegative ones and among those even about beta/2), and p(beta) = 2 -
M(beta) is given by (6), with the end-point values (7); the second value in
(7) is identically equal to Sono's 1 - sin 1 / (4 c_1 (1 - cos 1)).

## Findings

1. **WRONG-CITATION, line 221.** `\cite[(1.2)]{Johns26}` for the definition
   of p(2; F_C). In Johns (PDF text and TeX labels at commit 42c1fda) (1.2)
   is the pair of log-wide weights w_eta, w_eta^sm; p(C) is **(1.3)**
   (`eq:pC`), and p(lambda-bar; F) is (1.5), where he notes p(2; F_C) = p(C).
   Repair: cite (1.3) (or (1.3) and (1.5)).

2. **WRONG-CITATION (minor), lines 185-187.** Theorem 3 is attributed to Ye
   [Theorem 3.1] with "attained only at t = 2/5". Ye's theorem says
   "max_{0<x<=1} kappa(x) = 8/125, attained at x = 2/5"; uniqueness is not
   stated there (at best it is implicit in his Table 1; it is proved by the
   draft's own Section 3: the factorisation of g_2 - 8/125 at line 428 is
   correct and the other pieces are strictly below 8/125). Repair: drop
   "only" from the attributed statement, or attach uniqueness to Section 3.

3. **GAP (minor), lines 228 and 245.** The proposition assumes "Lemma 6.5 and
   Theorem 5.16" of Johns, but its proof also uses his Lemma 6.7 (Gauss
   transfer), Lemma 6.1 (masses), Lemma 7.1 (monotone/Lipschitz in C),
   Corollary 6.8, and "the proof of Lemma 4.1" for two families he does not
   treat (all q < Q; weights without q/phi(q)). All of these are elementary
   or (6.7) Lean-proved by Johns, and I checked 7.1 and the mass asymptotics
   by hand and numerically (H/Q^2 -> E/12, H'/Q^2 -> 1/(12 zeta(2)^2) at
   Q = 2e5), but as written the conditional statement does not list its
   hypotheses. Shortest repair: "Assume the results of [Johns26, Sections
   4-7] in the form stated there; of these, Lemma 6.5 and Theorem 5.16 are
   not formalised." Note also that part (a) at fixed eta is literally the
   last assertion of Johns's own Theorem 1.2 ("for every admissible w,
   liminf inf N_0^s/N >= p(C_G R_w)") applied to w_eta; the draft's additions
   are R_w exactly (Ye), the truncation eta -> 0, and part (b). The letter
   should say it that way.

4. **GAP (tiny), lines 127-131 (Remark 2(ii)).** "With h the Fourier
   transform of S ... the integral is Q(h) - 1 and the normalisation is
   int h = 1": h is complex-valued in general and Q is defined (line 60) for
   real h only; |S(0)| = 1 gives |int h| = 1. Repair (one line): multiply S
   by a unimodular constant so that int h = 1; the form P(h) = int |h|^2 -
   int int h(x) conj(h(y)) k(x-y) is positive semidefinite with a real
   symmetric kernel, so P(h) = P(Re h) + P(Im h) >= P(Re h) and int Re h = 1.
   With that, Sono's infimum is inf over real signed h of Q(h) - 1, which by
   Theorem 1 is M(2) - 1, so his constant is 2 - M(2) = p(2). Sono's class
   (g >= 0, g(0) = 1, g in L^1, Fourier support in [-2,2]; he also says
   "even") is therefore NOT the class of M(2) (it has no sign condition on
   h and is strictly larger); the two minima coincide because the signed
   minimiser is positive. The draft says this correctly. Additional
   confirmation that it is the same minimiser and not only the same number:
   Sono's kernel coefficients satisfy c_3/c_1 = tan(1/2), c_4/c_2 =
   -cot(sqrt3/2), c_2/c_1 = 0.37086 = b sin(sqrt3/2) / (a cos(1/2)), i.e. his
   kappa-tilde_0 is a multiple of f_2(1 - t).

5. **COSMETIC but relevant to the letter: numbering.** In the compiled
   document the conditional proposition is **Proposition 4** (the remark and
   the Farey theorem share the counter: Theorem 1, Remark 2, Theorem 3,
   Proposition 4, Lemmas 5-8), and the equations are numbered (1)-(13), not
   (1.1)-(1.7). The brief and `README.md` say "Proposition 3" (README also
   "Lemma 6" for what compiles as Lemma 8). Any letter must quote the
   compiled numbers.

6. **COSMETIC, line 132.** "The two expressions agree to 40 digits" can be
   replaced by an identity. With T = tan(1/2), u = sqrt3/2, Sono's printed
   c_1 gives 1 - cot(1/2)/(4 c_1) = 4/3 - (sin 1 + cot(1/2) cos 1)/4 +
   ((2 + cos 2u) tan u - sin 2u)/(12 sqrt3), and sin 1 + cot(1/2) cos 1 =
   cot(1/2), (2 + cos 2u) tan u - sin 2u = tan u. Hence Sono's M = 4/3 -
   cot(1/2)/4 + tan(sqrt3/2)/(12 sqrt3) exactly. (Numerically: difference
   1e-41 at 40 digits with my own transcription of c_1 = 6.75782136.)

7. **COSMETIC, lines 174-176 and 171.** Caption: "The last column is the
   lower bound printed there". True for kappa = 0, ..., 10 (all eight values
   match Johns's table after Theorem 1.4). The row kappa = infinity is not in
   his table; "0.6725..." is printed in his text as the value of p(1; F_1),
   not as a certified lower bound.

8. **COSMETIC, lines 143-148.** Johns writes lambda-bar, lambda-bar_T for the
   support (beta is the real part of a zero in his paper); "p(beta_T)",
   "beta_T" are the draft's notation. Theorem 1.4(a) is for the log-wide
   weights w_eta, w_eta^sm with eta <= eta_0(epsilon) and conductors in
   [eta Q, Q], not for a general "weighted family ... q <= Q". In a letter to
   him use his symbols and the restriction.

9. **COSMETIC, lines 326 and 359.** Two assertions are made without their
   one-line reasons: "the denominator in (4) is positive and b > 0" (all
   factors are cos/sin of angles in [0, pi/2); the numerator of b is a sum
   of two nonnegative terms that vanish only at beta = 1 and beta = 2
   respectively); "it [A f] is symmetric about beta/2" (f is, and k is even).

10. **COSMETIC, lines 251-254.** The comparison with Alpoge-Furman Remark 7.2
    omits that their 0.811 / 0.905 are stated at bandwidth 3/2 ("raise the
    admissible bandwidth ... to 3/2"), whereas the proposition is at
    bandwidth 2; Johns Section 8.6 makes this point. The sentence "neither
    confirms nor refutes" is correct as it stands.

No FATAL finding.

## What was checked, task by task

### (1) Theorem 1

By hand (all confirmed):

- Cramer: (4) solves (11); the left sides of (11) are value and derivative at
  beta-1 of line 1 of (5), the right sides those of line 2 (argument of the
  cosine at beta-1 is -mu). C^1 at x = 1 follows from symmetry. Denominator
  D = sqrt3 cos(alpha) cos(gamma) + sin(alpha) sin(gamma) >= sqrt3 cos(1/2)
  cos(sqrt3/2) > 0 on the whole range (numerically min D = 1.34996 at
  beta = 2). End points: beta = 1 gives f = cos(sqrt2 (x - 1/2)) on [0,1]
  with the first line reduced to the consistent point value a = cos(mu);
  beta = 2 gives f(1) = 1, f'(1) = 0 and the middle interval is a point.
  Both are covered by the proof as written.
- C^1 is exactly what is needed: A f = f + const - k*f with k*f in C^1(R), so
  A f in C^1(0,beta) iff f is; continuity kills jumps of the piecewise affine
  A f, continuity of the derivative kills kinks, symmetry kills the slope.
  (It is also necessary: A f = const forces f = const + k*f in C^1.)
- ODE (12) on the three pieces: on (0, beta-1): x-1 < beta-2 <= 0 so
  f(x-1) = 0, x+1 in (1, beta) so f(x+1) = f(beta-1-x) = a cos(x-alpha) -
  b sin(sqrt3 (x-alpha)); f'' = -a cos - 3b sin = f(x+1) - 2 f(x). On
  (beta-1, 1): x-1 < 0 and x+1 > beta, f'' = -2f. On (1, beta): by the
  invariance of (12) under x -> beta - x. f is continuous at x-1, x, x+1 in
  all three cases, so (k*f)'' is given by the second difference there.
- Positivity: a > 0 (tan mu tan gamma <= 1.00548 < sqrt(3/2)), b > 0,
  f >= f(0) on [0, beta-1], f(0) = (cos alpha cos mu cos gamma / D) *
  (sqrt3 - tan alpha tan gamma - 2 sqrt2 tan mu tan gamma), convexity bound
  tan mu tan gamma <= theta(1-theta) * 0.855 * 1.176 <= 0.25137, bracket >=
  0.3776. The three numerical inequalities hold: tan(1/2) = 0.546302,
  tan(1/sqrt2) = 0.854510, tan(sqrt3/2) = 1.175811 (margin 1.9e-4 on the
  last). The argument is complete. (Numerically the bracket is >= 1.0468 and
  min f = f(0) >= 0.4589 over beta = 1 + i/2000.)
- Lemma 5 (Q(h) >= (int h)^2, Q(h) > 0 for h != 0): correct. Lemma 6:
  correct as stated. (i) gives Q(g) >= m^2/Q(f) for nonnegative g only.
  (ii) gives the exact identity Q(g) = Q(g - f/int f) + m/int f for ALL real
  g with int g = 1, so with Lemma 5 f/int f is the unique minimiser over
  signed g; since it is nonnegative it is also the minimiser in the class of
  M(beta). m > 0 uses int f > 0, which the positivity step supplies.
- int f = 4a sin(alpha) + sqrt2 sin(mu); (k*f)(0) = int_0^1 (1-y) f(y) dy as
  displayed; m as displayed; elimination by (11) gives m = (4a cos alpha -
  cos mu)/3 + ((beta+2)/6) int f; (6) follows; (7) follows (1/a = cos alpha
  + sin alpha tan gamma / sqrt3 at beta = 2).

Numerically (`closed_form.py`, mpmath, 40 digits, formulas transcribed from
the tex): at beta = 1, 2, 9/5, 5/3, 3/2, 4/3, 5/4, 7/6, 12/11, sqrt2, pi/2,
e/2, (1+sqrt5)/2, 1+1/pi, 1+1e-9, 2-1e-9, 52/51, 102/101: oscillation of A f
on [0,beta] (41 equispaced points, the break points and points 1e-12 on
either side of them) <= 7e-41; matching residuals <= 2.3e-41; min f > 0;
quadrature values of int f and m agree with the displayed formulas to 5e-41;
2 - m/int f agrees with (6) to 3.5e-41. All nine values of Table 1 are
reproduced to the printed digits and lie in the printed enclosures. Johns's
floating-point remarks p(lambda-bar(50); F_1) ~ 0.6856 and
p(lambda-bar(100); F_1) ~ 0.6792 (his Section 9.6) are reproduced by (6):
0.685559, 0.679186.

Independent of the closed form (`independent.py`, float64):

- Rayleigh-Ritz in Legendre polynomials of degree 16 on the pieces cut at
  {0, beta-1, 1, beta}, with the dual bound of Lemma 6(i) from the grid
  minimum of A f_h: two-sided intervals of width <= 5.5e-13 at 14 supports,
  each containing the value (6). Examples: beta = sqrt2:
  [0.846252075375651, 0.846252075376017], closed form 0.846252075375651;
  beta = 2: [0.932282623935296, 0.932282623935596].
- Structure-free: step functions on n = 1000, 2000, 4000 equal cells of
  [0,beta] (exact cell integrals of the kernel, no knowledge of the break
  points, unconstrained KKT solution, which is positive), Richardson in h^2:
  agreement with (6) to 1e-12 at all 14 supports.

(numpy 2.0.2 on this machine prints spurious "divide by zero in matmul"
warnings; all results are finite and cross-consistent.)

### (2) Johns

Checked against `johnspdf/j.txt` (numbers) and `paper/main.tex` (labels):

| draft line | reference | status |
|---|---|---|
| 71 | (1.5), p(lambda-bar; F_1): f >= 0 even, L^2, support in [-lambda-bar/2, lambda-bar/2], int f = 1, Q_F as in (1) | matches; same functional and normalisation; draft's class drops evenness and translates, and says so |
| 143-148 | Theorem 1.4(a), lambda-bar_T = log(Q^2 T)/log(QT), (2+kappa)/(1+kappa) | matches (see finding 8) |
| 150 | Propositions 7.3, 9.24 (rational certificates at step functions) | matches |
| 151, 279 | Remark 7.4 (strict convexity; computation with int h = 0) | matches |
| 152 | identification of p(2) with Sono's constant | matches (his Sections 1.1, 1.3) |
| Table 1 | 0.932282, 0.912574, 0.894985, 0.865673, 0.824355, 0.797213, 0.764149, 0.727484; kappa <-> beta | all match the table after Theorem 1.4; last row see finding 7 |
| 196-202 | (6.1), (6.2), c_w, R_w, Lemma 6.5 (intervals of K <= Q^(2-eps) integers, constant (R_w + o(1)) W) | matches |
| 209, 247 | Table 5 row (1-u)^2: 1.2633 computed, 1.603, >= 0.841248 | matches |
| 221 | (1.2) for p(2; F_C) | WRONG, it is (1.3) (finding 1) |
| 228, 528 | Theorem 5.16, Hypothesis LS(C), Corollary 6.8, Lemmas 6.7, 6.1 | match |
| 245 | "not among the results formalised" | matches his A.4 (Theorems 1.2, 1.3, 5.16, Lemma 6.5, Corollary 6.8 not formalised) |
| 249, 469 | Definition 2.1 (bounded variation, support in [eta,1], eta in (0,1/2), int u w > 0) | matches |
| 250 | Section 8.6, about 0.805 for (1-q/Q)^2 without q/phi(q), floating point | matches |
| 517 | Lemma 4.1 | matches (weighted Riemann-von Mangoldt) |
| 539 | Lemma 7.1 | matches |
| 553 | Lemma 6.1, H ~ E I_w Q^2 | matches |
| 618-620 | commit 42c1fda, 8 October 2026 | matches the repository copy |

### (3) Proposition 4 ("3") and Section 4

- w_0(t) = (1-t)_+^2 is not admissible (support not in [eta,1]); Johns asks
  bounded variation only, no smoothness. w_eta = w_0 1_[eta,1] is admissible
  for 0 < eta <= 1/10. The draft applies his results to w_eta only.
- Lemma 7: c_{w_eta} = c_{w_0}(1 - 12 J(eta)), J as displayed; the upper
  bound is pointwise, the lower bound holds near t = 2/5. Correct.
- Lemma 8: correct (the omitted moduli contribute << eta^2 Q^2 T log Q;
  H_eta >> Q^2).
- Proof of (a): Corollary 6.8 gives LS(C_G R_{w_eta}), Theorem 5.16 gives the
  bound for the truncated family, Lemma 8 and Lemma 7.1 give the limit.
  Monotonicity is used in the right direction (C_0 <= 1.60286 implies
  p(C_0) >= p(1.60286)). Proof of (b): correct.
- Constants (`prop3.py`): E = 0.479145344433396 (primes to 2e6 plus prime
  zeta tail); C_G = 1.268773888585; C_0 = 96/(125 E) = 1.602853933410 <=
  1.60286; R_{w_0} = 16 pi^2/125 = 1.2633093633394379; E zeta(2)^2 =
  1.296475346512 <= 1.296475347. My own even step function with 400 cells,
  evaluated in exact rational arithmetic, gives p(2; F_1.60286) >=
  0.8412644908 (claimed 0.84126449: confirmed; finer grids give 0.8412672,
  and 0.8412679 at C_0 itself). Then (1 + 0.84126449)/2 = 0.9206322,
  1 - 1.296475347 * 0.15873551 = 0.7942033, 1 - 1.296475347 * 0.07936776 =
  0.8971017. All four printed numbers are correctly rounded down.
- Section 3 (the draft's own proof of 8/125): partial summation, the
  remainder bound, the value 0.140615 < 0.1407 at x = 200 and the
  factorisation at n = 2 are correct; I re-ran the finite range 3 <= n <=
  2000 in exact rational arithmetic with my own code: every bound is below
  1/16.

### (4) Ye and Sono

- Ye: Theorem 3.1 (8/125 at x = 2/5; finding 2), (3.2) (all windows, error
  term), (6.2) = 16 pi^2/125 = 1.2633093633..., identification with the
  1.263... of Alpoge-Furman Remark 7.2 (his introduction), Section 7 (support
  3/2, kernel |t| on [0,1] and C|t| on (1,3/2], Table 2: 0.78666, 0.78890,
  0.80909): all as the draft says. Bibliographic data match the Zenodo
  record.
- Sono: Theorem 1.1 (M = 0.93228262...), Remark 1.2(2) (M = 1 - sin 1 /
  (4 c_1 (1 - cos 1))), Section 3 (g = S S^*, K(0,0)^-1), equation (3.7)
  (kappa'''' + 4 kappa'' + 3 kappa = 0, roots +-i, +-i sqrt3): all as the
  draft says. See findings 4 and 6.
- Alpoge-Furman Remark 7.2 was read (`af72/af.txt`): weights (1-q/Q)^2,
  constant "1.263...", proportions 0.811 and 0.905, no proof: as the draft
  says (finding 10).

## Not checked

- The proofs of Johns's Lemma 6.5, Theorem 5.16 and the other statements of
  his that the proposition uses (statements read, proofs not audited); Ye's
  proofs.
- The author's scripts `closed_form_check.py`, `pc_enclosure.py`,
  `rw_certify.py`, `pcert.py` were neither read nor run; their outputs quoted
  in the draft were reproduced by independent code, except that the
  enclosures of Table 1 were only checked to contain the closed-form values
  and my own two-sided intervals (they do), not regenerated.
- The claims "computed before (6) was found", the prior-art search of
  Section 5, the statement about what the project rebuilt in Lean, and the
  references [Mon75], [CCLM17], [Dav] (not opened).
- Novelty (out of scope). Layout (three overfull boxes at lines 113, 375,
  422).
- My dual bounds use a grid minimum of A f_h in float64, and my value of E
  uses a prime-zeta tail rather than directed rounding: numerical
  confirmation, not interval proofs.

## Round 2 (re-read of the fixes and of the letter)

16 November 2026, 12:28. Objects: `extremal-note.tex` as changed after
round 1 (md5 49082ac0..., diff `scratchpad/note/review1-fixes.diff`, every
hunk read; the file still compiles, numbering unchanged: Theorem 1, Remark 2,
Theorem 3, Proposition 4, Lemmas 5-8), and `letters/johns-letter.md`, section
"## Text" (md5 of the file e47fe490...). Line numbers refer to the current
tex. Referee code for this round: `round2.py`, `round2.log` in the same
scratch directory as before.

**Verdict.** No FATAL finding in the fixes or in the letter. Three small
findings in the tex (R1-R3) and six wording points in the letter (L1-L6), of
which L1 is the one a specialist recipient could read as claiming more than
is proved.

### (A) The fixes

(i) **Remark 2(ii), Sono (lines 128-145).**

- The reduction: correct. With h = u + iv, the cross terms of
  int int h(x) conj(h(y)) k(x-y) cancel because k is real and even, so
  P(h) = P(u) + P(v); P(v) = Q(v) - (int v)^2 >= 0 is Lemma 5; int u = 1
  after the phase normalisation, so P(u) = Q(u) - 1. "The integral is P(h)"
  is correct (Plancherel and the Fourier transform (1-|t|)_+ of
  (sin pi x / pi x)^2), and h is in L^2 because g = |S|^2 is in L^1.
- **R1. GAP (tiny), lines 133-135.** "So Sono's minimum is the infimum of
  Q(h) - 1 over real h with int h = 1" is drawn from the inequality
  P(h) >= Q(Re h) - 1 alone, which gives only "Sono's minimum >= the
  infimum". The converse is true but not written: every real h in L^2
  supported in an interval of length 2 with int h = 1 is the transform of
  an S of exponential type 2 pi with S(0) = 1, g = |S|^2 is nonnegative,
  integrable, has Fourier support in [-2,2] and g(0) = 1 (and is even,
  which Sono's Section 2 also asks, because h is real), and its integral is
  P(h) = Q(h) - 1. Repair: add the clause "and conversely every such real h
  arises from an admissible g = |S|^2".
- The displayed identity: correct, checked against Sono's printed c_1 by
  hand and numerically (30 digits: both sides, and each of the two
  simplifications, agree to 0; my transcription of c_1 evaluates to
  6.75782136, his printed 6.757821...). The step from his
  1 - sin 1/(4 c_1 (1 - cos 1)) to 1 - cot(1/2)/(4 c_1) uses
  sin 1/(1 - cos 1) = cot(1/2), which is left implicit; fine.
- "which by Theorem 1 is M(2) - 1, and his constant is p(2)": correct
  (his M is 1 minus the minimum).

(ii) **Sentence on Theorem 1.2 (lines 266-269).** Checked against Theorem
1.2 as printed: "More generally, for every admissible w, liminf_{Q} inf_T
N_0^s/N >= p(C_G R_w), where R_w >= 1 is the explicit Farey constant (6.2)",
with F = F(Q,w) the primitive characters with w(q/Q) > 0, weights
w(q/Q) q/phi(q), T in [(log Q)^a0, (log Q)^A0], N_0^s the simple zeros on
the line, and p(C) = p(2; F_C) by (1.3)/(1.5). For w = (1-u)^2 1_[eta,1]
(admissible) this is literally the simple-zero inequality of (a) for the
family eta Q <= q < Q with the constant p(2; F_{C_G R_w}). It is the last
assertion of the theorem, and it covers N_0^s only, which is what "the first
inequality" says. **No finding** on substance.
**R2. COSMETIC, line 266.** "the first inequality of (a)" is, as stated in
the proposition, a sum over all q < Q; for the truncated weight the family
is eta Q <= q < Q. Say "the analogue of the first inequality of (a) for the
conductors in [eta Q, Q)". Likewise "the value (9) of R_w" is the value for
the untruncated weight; for the truncated one it is Lemma 7.

(iii) **The list (lines 262-266).** The list "Lemmas 4.1, 6.1, 6.7 and 7.1
and Corollary 6.8" is complete: these, Lemma 6.5, Theorem 5.16 and
Definition 2.1 are all the items of Johns cited in Section 4.
**R3. WRONG-CITATION by implication (minor), lines 262-266.** The sentence
sets Lemma 6.5 and Theorem 5.16 apart as "not among the results formalised
there" and then lists Corollary 6.8 among "the others". Johns's A.4 says:
"Also not formalised are Lemma 6.5, Corollary 6.8, Lemmas 6.9, 6.10 and
6.11, and Propositions 5.12 and 6.23". Repair: "Lemma 6.5, Corollary 6.8
and Theorem 5.16 have written proofs and are not among the results
formalised there; the others used in Section 4 are his Lemmas 4.1, 6.1, 6.7
and 7.1." (Of these he states only for 6.7 that it is proved in Lean; the
sentence as repaired asserts nothing about the rest, which is right.)
Residual from round 1, COSMETIC: the proposition now assumes his results
"in the form stated there", but Lemma 8 (line 546) uses "the proof of"
Lemma 4.1 for the weights (1-q/Q)^2 without q/phi(q), a family his lemma
does not state; that step is the classical Riemann-von Mangoldt count and
needs no assumption on Johns; cite it as such.

(iv) **Remark 2(iv) (lines 154-161).** Checked against Theorem 1.4(a):
eta_0(eps) independent of a_0 and kappa_1, eta in (0, eta_0], w in
{w_eta, w_eta^sm}, T in [(log Q)^a0, Q^kappa_1], bar-lambda_T =
log(Q^2 T)/log(QT) by (1.4), conductors in [eta Q, Q] (his own phrase).
**No finding.** One nuance, COSMETIC: his statement is
liminf_{Q -> infinity} inf_T (N_0^s/N - p(bar-lambda_T; F_1)) >= -eps; "is
at least p(beta_T) - eps" omits "in the limit Q -> infinity".

(v) **Caption of Table 1 (lines 187-191).** Accurate: the eight values for
kappa <= 10 are in the table after his Theorem 1.4; kappa = infinity is
not; "p(1; F_1) = 0.6725..." is in his text after (1.5) and again after the
table. **No finding.**

(vi) **Uniqueness sentence (lines 209-210).** Section 3 does prove
G(t) < 8/125 for every t != 2/5: G = 0 for t >= 1; on [1/2,1], G <= 1/16;
on [1/3,1/2] the factorisation is strict off t = 2/5; on [1/200, 1/3] the
bounds are below 1/16 (re-run with my own code in round 1); for t <= 1/200,
2 pi^2 G <= 1.1407 < 1.2633. These ranges cover (0, infinity). **No
finding.**

(vii) **Method paragraph (lines 627-636).** Accurate as a description of
what I did: the proofs of Theorem 1 and Proposition 4 were re-derived, the
quoted statements of Johns, Sono and Ye were read against the texts, and
the numerics are from code of my own. It is accurate for the passages
changed after round 1 only by virtue of this second round. It understates
slightly (the proof of Theorem 3 in Section 3 and the wording of
Alpoge-Furman's Remark 7.2 were checked too) and it claims nothing I did not
do; the things I did not check ([Mon75], [CCLM17], [Dav], the literature
search, the author's scripts) are not claimed. "Checked" should not be read
as certified: my numerics are not interval proofs. **No finding.**

Other hunks (date line; display of (7); the reason for b > 0 at lines
352-354; the symmetry clause at 387-388; align/gather reformatting of the
two displays; (1.3) at line 237; "at bandwidth 3/2" at 276-277): read, all
correct, **no finding**. Not checked: the new sentence on D'Souza's preprint
(lines 618-621); that source is not among the downloads and novelty is out
of scope.

### (B) The letter, section "## Text"

Item 1. From his repository at 42c1fda (text only, nothing executed):
commit id correct; `Families.thmMain` (`lean/Families/Headline.lean`) and
`Families.Hybrid.thmH` (`lean/FamiliesH/Headline.lean`) are the names his
`audit.sh` and paper use; the three axiom names are the ones his audit
expects. **No finding.** (Build facts out of scope; our logs in the
scratchpad do show "9001 jobs" and 185 built modules.)

Item 2. The four bandwidth-2 values 0.932282, 0.885912, 0.738253, 0.722418
are printed in the row kappa = 0 of the table after Theorem 1.4, and the
seven others in its column (a). **No finding.** Corroboration outside my
brief: my own 400-cell step functions (float) give, after truncation to six
decimals, exactly his eight values of column (a) and 0.885912.

Item 3. `lean/scripts/audit.sh` line 71 uses `grep -rnP` inside
`if ...; then FAIL; else echo "native_decide: none"`, so a grep that
rejects -P falls into the else branch, as the letter says; a separate
`scripts/Audit.lean` exists. `lean/Families/Phase1/A/Axioms.lean` and
`lean/Families/Ported/Second/StatementCheck.lean` exist and no `.lean` file
in the repository imports either. **No finding.**

Item 4. Formulas for alpha, gamma, mu, a and p: identical to (3), (4), (6)
of the note. End points: correct. The seven decimals: each is the closed
form correctly rounded to ten places (`round2.log`). "Frequencies 1 and
sqrt3 on the two outer pieces and sqrt2 in the middle": correct. "It is the
minimiser among signed functions as well": correct, and it is what Theorem
1 states (unique minimiser among all real L^2 functions with integral 1).
"Theorem 1 of the attached note": correct number. No sentence claims more
than is proved. Wording points:

- **L2. COSMETIC.** The letter rounds to nearest; Table 1 of the attached
  note prints the same numbers truncated with dots. Four of the seven
  differ in the last digit (kappa = 1/4, 1/2, 1, 10: ...9973 / ...9972,
  ...6998 / ...6997, ...2547 / ...2546, ...1287 / ...1286). Say "rounded",
  or use the note's digits.
- **L3. COSMETIC.** Five of the seven exact values differ from his printed
  bounds in the sixth decimal (0.865674 / 0.865673, 0.824356 / 0.824355,
  0.797214 / 0.797213, 0.764150 / 0.764149, 0.727485 / 0.727484). That is
  as it should be (his are 400-cell lower bounds), but items 2 and 4 read
  together invite the question; one clause ("your printed values are lower
  bounds; the exact values exceed them by at most 1.3e-6") settles it.
- **L4. COSMETIC.** "The kappa-column of Theorem 1.4" (subject line, items 2
  and 4): the kappa column is literally the column of the values of kappa.
  What is meant is his column "p(bar-lambda; F_1) >=, (a)" of the table
  after Theorem 1.4.
- **L5. COSMETIC.** "Write beta for your bar-lambda and put alpha = ...":
  in his paper beta is the real part of a zero and alpha the argument of
  the form factor F_C(alpha). Harmless since the letter declares it;
  theta and phi would avoid the collision.

Item 5. "R_w = 1.2633 is 16 pi^2/125 exactly: Ye, Theorem 3.1 and (6.2)":
correct (Table 5 row, Ye's numbering, same normalisation as his (6.2));
"C_G R_w = 96/(125 E) <= 1.60286": correct; "p(C_G R_w) >= 0.841264":
correct in his notation p(C) of (1.3), and unconditional. "The last
assertion of your Theorem 1.2, applied to (1-u)^2 cut off at eta, with
eta -> 0": correct description of Proposition 4(a) (see (ii) above; the
passage to eta -> 0 and to all q < Q is the note's Lemma 8 and his Lemma
7.1). "Over all q < Q": as in the proposition. "A comparison of total
weights gives 0.794203": correct description of (b) (H/H' -> E zeta(2)^2).
"Proposition 4 of the note": correct number.

- **L1. GAP in wording (the one over-reading risk).** "...then gives
  0.841264 for the weights ... and ... 0.794203 for ...": the sentence does
  not say what the numbers are. They are lower bounds, for the liminf of the
  weighted proportion of simple zeros on the critical line, in the range
  (log Q)^a0 <= T <= (log Q)^A0 of his Theorem 1.2 only, and they hold on
  the strength of his Theorem 1.2 / Lemma 6.5 / Theorem 5.16, which he lists
  as not formalised. To their author the last point is implicit in "your
  Theorem 1.2", but "gives 0.841264" can be read as a value rather than a
  bound, and nothing excludes the polynomial heights of his Theorem 1.4.
  Shortest repair: "then gives a weighted proportion of simple zeros on the
  critical line of at least 0.841264, in the range of T of Theorem 1.2, for
  the weights (1 - q/Q)^2 q/phi(q) over all q < Q, and a comparison of
  total weights gives at least 0.794203 for ...".
- **L6. COSMETIC.** He will set 0.794203 beside his own 0.805 for the same
  weights (Section 8.6, Table 7). The two do not conflict (his is a
  floating-point value by the Toeplitz route, not certified; ours is a
  bound through the Gauss route and a crude weight comparison), but the
  letter leaves him to work that out. Optional clause: "(a bound, below the
  floating-point 0.805 of your Section 8.6)".

Opening paragraph. "Thank you for citing our deposit": his reference [32]
is cited in his Table 1 and in Section 1.5. Correct. "Your README asks for
outside checks and corrections": his README says "Comments, questions and
corrections are welcome by e-mail" and "Human expert review is still
pending"; it does not ask for outside rebuilds in so many words. COSMETIC:
"welcomes comments and corrections" is what it says.

### Not checked in round 2

The build and kernel-replay facts of item 1 and the exact-rational
evaluations behind item 2 (our logs, out of scope by instruction; only the
float corroboration above); the header of the letter above "## Text"; the
D'Souza sentence in Section 5 of the note.
