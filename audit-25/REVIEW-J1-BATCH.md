# Review of the J1 edit batch (second reader, hostile)

Date: 19 November 2026. Reader: Fable, second reader of the uncommitted
working-tree diff against HEAD (c8d97d8) in latex/family-theorem.tex,
latex/review-package.tex, lean/ZetaGap/ZetaGap/FamilyTheorem.lean,
audit-25/CHANGES-251.md and audit-25/scripts/chainD_recompute_J1.py.
Sources read in full: audit-25/J1-derivation.md, J1-hostile-check.md,
J1-hua-yang-uniformity.md. Nothing in the batch was edited. Line numbers
below refer to the working tree.

## 0. Verdict

**ACCEPT WITH FIXES.** Two required fixes (F1, F2), neither in the
mathematics of the batch: one stale number in Part II that the batch
did not visit, and the opening paragraph of CHANGES-251.md. Two optional
fixes (F3, F4). Every changed statement and display checked is a correct
consequence of the verified J1 analysis; every recomputed number agrees
with the editor's to all printed digits; the editor is right and the
hostile check wrong on the two numerical disagreements; the mirrored
environments are token-identical (checker PASS); prose_lint output is
identical to the baseline for both files.

## 1. Statements and displays (task item 1)

Checked against J1-derivation.md section 2, J1-hostile-check.md
sections 2-4 and my own derivations.

- **Theorem 1.1 / thmE.** Rate O(loglog q/log q + (log q)^{-eps0});
  "implied constants depend only on eps0 and C". Correct: the leading
  term is (2/3) C loglog q/log q (H's Taylor expansion at 1, hostile
  section 3), the buffer is (27/32)(1+eps0/4)^2 (log q)^{-eps0}(1+o(1)),
  and every other term is O(1/log q) (hostile section 3, confirmed by my
  reading of the Section 5 ranking and B.7). C is fixed in the setup, so
  the dependence of the constants on C is legitimate.
- **Error display (Section 1).** 2/3 - H(1-d) = (2/3)d + d^2 + O(d^3):
  verified (residual 1.0e-6 at d = 0.01, cubic). Buffer display:
  6(3 lambda/8)^2(1+eps0/4)^2 l^2/(log q)^{2+eps0} = (27/32) lambda^2
  (1+eps0/4)^2 (l/log q)^2 (log q)^{-eps0}, and lambda^2 = 1 -
  O(loglog q/log q), (l/log q)^2 = 1 + O(loglog q/log q): correct. The
  ranking sentences: taper terms O(1/log q) are a factor of order loglog q
  below (2/3) C loglog q/log q (correct); for eps0 >= 1 the leading term
  exceeds the buffer for all large q (at eps0 = 1: 2 loglog q/log q
  against 1.318/log q, true once loglog q > 0.66), for eps0 < 1 the
  buffer exceeds it (power against log-power): correct. "Buffer exceeds
  2/3 - H from 10^{36.33} on at eps0 = 0.5": my crossing 36.3247, no
  second crossing to 10^{400}; "stays below it for q >= 10^{5.5} at
  eps0 = 1, 2": no crossing anywhere on [10, 10^{400}] and the asymptotics
  keep it so. "Congruence term below both for every q >= 10^{5.5}": my
  crossings cong = buf at 10^{3.88}, 10^{4.24}, 10^{5.34} and cong =
  2/3 - H at 10^{2.83}, 10^{3.22}, 10^{4.62}; max cong/buf over
  q >= 10^{5.5} is 0.12 / 0.14 / 0.63. Correct. Note that the old
  "q >= 10^4" would be false at eps0 = 2 (cong/buf = 3.8e4 near 10^4,
  where lambda is near 0), so the move to 10^{5.5} was necessary.
- **Admissibility paragraph (Section 1).** q_0 "depends also on C";
  values at C = 2 + eps0: 10^{314}, 10^{148}, 10^{71}. Correct (section 3).
- **Corollary 1.2 / corbridge.** Rate in Q; "eps0 and C ... enter via T_q,
  lambda and the threshold q_0". Correct. Proof: eps_q <= c_1(...)
  (renamed from C, resolving the clash with the bandwidth constant);
  "the bound being decreasing in q for q > e^e": loglog q/log q is
  decreasing for log q > e and (log q)^{-eps0} for q > 1, correct;
  "log sqrt Q = (1/2) log Q, so the bound changes by at most the factor
  max(2, 2^{eps0})": (loglog Q - log 2)/((1/2) log Q) < 2 loglog Q/log Q
  and ((1/2) log Q)^{-eps0} = 2^{eps0}(log Q)^{-eps0}, correct.
- **Remark 1.3.** "T_q/T_Q = 1 + O(1/log Q), a factor loglog Q below the
  loglog Q/log Q term": correct. "extends to every T with ... <= (log q)^A
  when C >= A": consistent with Appendix E (section 4 below).
- **Corollary 3.5(ii) proof.** lambda >= 8/9 iff log q >= 9C loglog q;
  thresholds 10^{45.45}, 10^{57.24}, 10^{81.93}: my roots 45.4428,
  57.2371, 81.9222, rounded up. lambda >= 1/2 iff log q >= 2C loglog q;
  10^{5.53}, 10^{7.39}, 10^{11.34}: my roots 5.5213, 7.3825, 11.3323.
  The "larger than any other threshold" clause is gone, correctly; at
  eps0 = 2 the 8/9 threshold (10^{81.93}) now lies above q_0 = 10^{71},
  and the text says that it binds only the rounded display, which no
  downstream step uses (grep for varepsilon_0/9: lines 1077 and 1099
  only, both inside the corollary). Correct.
- **Lemma 4.3.** m(lambda_1) - m(lambda) at log q = 100: my values
  2.945e-3 (eps0 = 0.5), 3.015e-3 (eps0 = 1), below the printed 3.0e-3
  and 3.1e-3. "1 - lambda_1 = 1 - lambda + O(1/log q)": lambda -
  lambda_1 = lambda(2 log 2 - 1)/ell_1, correct. The new expansion of
  H(lambda_1(q)) follows.
- **Lemma 4.4 Scope.** "for every q >= 20, with q/(2X) > pi (Appendix
  B.4)": follows from the B.4 identity (below). "X >= q forces T >=
  2 pi q^{(1-lambda)/lambda}, which at lambda(q) is 2 pi (log q)^{C/lambda}
  > T": X >= q iff lambda l >= log q iff log T - log 2 pi >= log q
  (1-lambda)/lambda, and q^{(1-lambda)/lambda} = exp(C loglog q/lambda) =
  (log q)^{C/lambda}; since C/lambda >= C >= 2 + eps0 and 2 pi > 1 this
  exceeds T. Correct (needs lambda > 0, i.e. A2, which holds wherever the
  lemma is used). The old "a power of q" was wrong under the new choice
  and the correction is right.
- **Remark 4.5(ii).** "the margin q/X ~ (log q)^{C-2-eps0}": X/q =
  (2 pi)^{-lambda}(log q)^{2+eps0-C}(1+o(1)), so q/X is of that order;
  the divisor loss X^{o(1)} = exp(O(log q/loglog q)) exceeds every
  polylog. Correct. (iii): history sentence, correct as history.
- **Section 5 chain and "rate of the o(1)".** X/(qT) = (2 pi)^{-lambda}
  (qT)^{lambda-1} and (qT)^{lambda-1} = exp(-C loglog q (1 + log T/log q))
  = (log q)^{-C}(1+o(1)): correct. O_1, O_2 relative sizes (log q)^{-C-1},
  (log q)^{-C-2}; cross terms and trace prime part O(q^{-1/2+o(1)}) by
  lambda <= 1; none above (log q)^{-3-eps0} for C >= 2 + eps0: correct
  (hostile item 1). The ranking paragraph is consistent with Section 1.
- **Proposition 5.1 (prop:uniform).** Hypothesis carries C >= 2 + eps0;
  (g) is the Taylor expansion; proof sentence lists the three sizes.
  Correct.
- **Proposition 7.3(c).** "inside the O(1/log q)": O(1/L) with 1/L <=
  2/log q. Proof: factor ~31 at log q = 100, eps0 = 0.5, C = 2.5: my ratio
  31.15. Correct.
- **Lemma F Step 4.** O(X log^2 X/q) = O((log q)^{4+eps0-C}), X/q ~
  (log q)^{2+eps0-C}; o(1) for C > 4 + eps0, and (i) then asymptotically
  an equality. Correct; this is the hostile check's second wording, and
  no step consumes the remark (hostile item 3, which I re-checked by
  grep: "asymptotically an equality" has one occurrence).
- **B.4.** The identity log(q/2X) = (C-2-eps0) loglog q + log pi +
  (C loglog q/log q)((2+eps0) loglog q - log 2 pi) is verified by
  expansion. First term >= 0 for C >= 2 + eps0; third term > 0 once
  (2+eps0) loglog q > log 2 pi, which for every eps0 > 0 holds from
  q > 12.3, so "for every q >= 20" is a valid sufficient range. Hence
  q/(2X) > pi for all q >= 20 (my minimum of q/(2X) over [20, e^{2000}]:
  3.698, 3.990, 4.850 at eps0 = 0.5, 1, 2; limit pi). "For C < 2 + eps0
  ... X > q/2 for all large q", "at C = 2 + eps0, q/(2X) -> pi": correct.
- **B.7.** Display and the two relative bounds: correct (above). "X/q
  need not tend to 0 (tends to 1/2 pi at C = 2 + eps0)": my value at
  log q = 10^6 is X/q = 0.15898 against 1/2 pi = 0.15915. Correct.
- **D.5.** The uniformity sentence: m_lambda(v) is displayed in D.5 as a
  rational function of the three integrals with denominator
  lambda (int v)^2; the ramp of width 1 in u is width 1/L in s; int
  psi*_lambda = sqrt 2 sin theta/lambda is decreasing in lambda with
  value 0.9187 at lambda = 1; so the denominator is bounded below on
  [1/2, 1]. Matches hostile item 7. "a factor of order loglog q below
  (H*)'(1) C loglog q/log q": correct.
- **Theorem 1.1-MT.** Hypothesis, rate and the coefficient sentence
  ((H*)'(1) = 0.684755... = (1/2) cot^2(1/sqrt 2); I get 0.68475509).
  Correct.
- **D.7.** A3 (L >= 6) from 10^{4.39}, 10^{4.93}, 10^{6.25}: my roots
  4.3842, 4.9237, 6.2461. Shifted A7 roots 313.75 / 147.88 / 70.70 and
  0.37/eps0: my 313.75302 / 147.87656 / 70.69911, deltas 0.7436, 0.3735,
  0.1864 (times eps0: 0.372, 0.374, 0.373). Quoted thresholds unchanged
  at 10^{314}, 10^{148}, 10^{71}: correct. First-order crossing at
  1 - lambda = 0.32252886, near 10^{10.83}, 10^{14.04}, 10^{20.85}: my
  10.8261, 14.0419, 20.8523. A8 roots and "more than fifty orders"
  (304, 138, 57): correct. "factor at most 1.72 wherever L >= 6":
  (1-2/L)^2/0.7636^2 -> 1.715, correct.
- **Appendix E.** Table 1 A2 "C LL < log q"; A5 "every q >= 20 when
  C >= 2 + eps0"; A6 "holds wherever A3 does" (my max D_0/T over
  [A3 root, e^{5000}]: 0.02567, 0.00626, 0.00030, all far inside 1/4);
  "D_0/T <= 0.026 for q >= 10^4": correct. A1-A4 roots, A5's X >= 2 half,
  Table 2, A8 and prime-part roots, Corollary 1.2 squares, "why the first
  is not twice" (627 != 628 while 296 = 2*148, 142 = 2*71): all correct,
  see section 3.
- **Accessible q.** All numbers correct (section 3); H(lambda(q)) is
  increasing for log q > e (lambda increasing, H' > 0 on (0, sqrt 3)), so
  the "needs q >= ..." statements are right as thresholds. The 5/6
  deficit expansion is half of the 2/3 one. Correct.
- **Uniformity in T.** Section 4 below.

Scope words checked on every hunk (all / only / every / at least / at
most / uniform / for q >= / throughout): each change is one of those
listed in CHANGES-251 "Gates", and each is justified above. No
unintended scope change found.

## 2. Residues of the old choice (task item 2)

Grep of both tex files for loglog, 1/\log\log, "faster than every
power", "a full logarithm", 10^{36x}, 361, 169, 77, 81905, 1.50981, 3519,
1617, e^{e, 723, 339, 155, 7.84, 5.32, 4.40, 8.37, 7.35, 8.35, 0.035,
13.98, 3.37, 9.65, 3.1005, seventy, q >= 10^4, and (\log\log q)^{-k}.

- **One residue, missed by the batch:** family-theorem.tex line 2269
  (Part II, lambda in (1,2)): "its computed values at eps0 in {0.5, 1, 2}
  are at most 0.035" refers to Appendix E's D_0/T values, which the batch
  changed to 0.026 (line 3820). Fix F1.
- Everything else found is legitimate: line 123 ("faster than every
  power" is the window transform), line 143 (log T = O(loglog q)), lines
  1520-1522 (history of the versions through 2.5, explicitly dated), the
  (2+eps0)(loglog q)^2 (log q)^{-(2+eps0)} end-effect term (lines 408,
  1661, 1767, 1864, 2860, 2872, 3940), line 2052, lines 3251-3255
  (loglog 4 kappa), review-package.tex 936 (tail/window) and 1532
  (2.4.6 scope note, history).
- Section 1 "the tail passage of Section 5, which decays faster than
  every power of log q": still true (theta_0 << (log q)^{-K}).
- Repository-wide (outside audit-*, WORKLOG, external-review, letters,
  repositioning, releases) the old choice survives in historical audit
  files (family-theorem-draft.md, proof-audit.md, boundary-conditions-
  audit.md, g3-diagonal-import.md, case-iv-stress.md, NOTE.md,
  certificate-empirical-check.md, gevrey-window-functional.md) and in
  PLAN-HUMAN.md:227. Those are records, not the article; but the Section 1
  footnote cites two of them as the home of "the numerical checks cited
  in this section" without saying that they were computed at the old
  bandwidth. Optional fix F4.

## 3. Independent recomputation (task item 3)

My own code (python3 -I, float arithmetic, scan plus bisection with pole
rejection, written before reading or running the editor's script;
/private/tmp/claude-501/-Users-pruzze-Dev-zeta-explorations/cccc8fef-d683-4dab-ab8c-84e4a374968f/scratchpad/myrecompute.py)
from the paper's own definitions: lambda = 1 - C loglog q/log q,
T = (log q)^{2+eps0}, l = log(qT/2 pi), L = lambda l, D_0 =
(3 lambda/8)^2 (1+eps0/4)^2 l^2, C_rho = 2 e^{9/2}/I_b with I_b =
7.0298584066e-3, A7 as printed in Table 1, A8 as printed with a = 1 - 2/L
and the nominal trace terms 4l/T + 4 q^{-1/2} (prime-part form:
8 lambda (2 T^{1/2} + 1) q^{-1/2}), H = 2 - 1/lambda - lambda/3, H* = 2 -
(cot theta + theta)/sqrt 2 with theta = lambda/sqrt 2, C = 2 + eps0.
Sanity check: at the old lambda = 1 - 1/loglog q my A7 roots are
10^{361.31802}, 10^{169.44675}, 10^{77.13556}, the printed 2.5 values.

| quantity | eps0 = 0.5 | eps0 = 1 | eps0 = 2 | paper (new) |
|---|---|---|---|---|
| A7 root, log10 q | 313.00939 | 147.50306 | 70.51274 | 313.01 / 147.50 / 70.51; 10^{314} / 10^{148} / 10^{71} |
| square | 626.01877 | 295.00611 | 141.02549 | 626.02 / 295.01 / 141.03; 10^{627} / 10^{296} / 10^{142} |
| A7 with C_rho^2 * 1.1025 | 313.75302 | 147.87656 | 70.69911 | 313.75 / 147.88 / 70.70 |
| H at A7 root | 0.65092 | 0.62955 | 0.56509 | 0.6509 / 0.6295 / 0.5650 |
| 6 D_0/T at A7 root | 0.03954 | 0.00382 | 0.00007 | 0.0395 / 0.0038 / < 1e-4 |
| H = 0.5, log10 q | 23.2057 | 29.5350 | 42.8537 | 23.21 / 29.54 / 42.86 |
| H = 0.6044 (Sono) | 66.3203 | 83.1667 | 118.3302 | 66.33 / 83.17 / 118.34 |
| H = 2/3 - 0.01 | 525.2373 | 649.0847 | 904.7683 | 525.24 / 649.09 / 904.77 |
| lambda = 8/9 | 45.4428 | 57.2371 | 81.9222 | 45.45 / 57.24 / 81.93 |
| lambda = 1/2 (largest) | 5.5213 | 7.3825 | 11.3323 | 5.53 / 7.39 / 11.34 |
| A2 largest root | none | 1.9701 | 3.7407 | every q / 1.98 / 3.75 |
| A3 (L = 4) | 3.4844 | 4.0516 | 5.4360 | 3.49 / 4.06 / 5.44 |
| A3-MT (L = 6) | 4.3842 | 4.9237 | 6.2461 | 4.39 / 4.93 / 6.25 |
| A4 (LT = 2 pi) | 1.3558 | 2.0192 | 3.7412 | 1.36 / 2.02 / 3.75 |
| A5, X = 2 (log q) | 3.8925 | 5.6064 | 9.3241 | 3.90 / 5.61 / 9.33 |
| A5 size half | no root; min q/(2X) on [20, e^{2000}] = 3.698 / 3.990 / 4.850 | | | every q >= 20, q/(2X) > pi |
| max D_0/T, q >= 10^4 | 0.02567 | 0.00626 | 0.00030 | <= 0.026 |
| A8 root (Table 1 form) | 8.9758 | 9.1979 | 13.2130 | 8.98 / 9.20 / 13.21 |
| A8 root (prime-part form) | 9.1561 | 9.4041 | 13.2407 | 9.16 / 9.40 / 13.24 |
| 1 - lambda = 0.32252886 | 10.8261 | 14.0419 | 20.8523 | 10.83 / 14.04 / 20.85 |
| buffer = 2/3 - H | 36.3247 | none | none | 36.33 / below / below |
| cong = buffer | 3.8848 | 4.2405 | 5.3392 | below 10^{5.5} |
| cong = 2/3 - H (largest) | 2.8347 | 3.2208 | 4.6171 | below 10^{5.5} |
| m(lambda_1) - m(lambda), log q = 100 | 2.945e-3 | 3.015e-3 | 3.164e-3 | < 3.0e-3 / < 3.1e-3 |
| (2/3 - H)/(that), log q = 100 | 31.15 | 37.89 | 51.97 | ~31 at eps0 = 0.5 |
| X/(qTl) exponent at log q = 10^4 | -3.7051 | -4.2076 | -5.2139 | -> -C-1 |

Every entry agrees with the paper and with the editor's printed output
(CHANGES-251, "New mode") to all printed digits. Afterwards I ran the
editor's script (/usr/bin/python3, needs numpy and mpmath; it fails under
python3 -I for lack of numpy) in new mode; it reproduces the output
quoted in CHANGES-251 exactly.

**The disagreement with the hostile check.** The editor is right. At the
eps0 = 1 root, log q = 147.50306 * log 10 = 339.64, loglog q = 5.8279,
delta = 3 * 5.8279/339.64 = 0.051478, H(1 - delta) = 2 - 1/0.948522 -
0.948522/3 = 0.62955, not 0.634; at eps0 = 0.5 the same gives 0.65092,
not 0.653; at eps0 = 2, 0.56509, not 0.574. Sono's value at C = 2.5: at
10^{52}, delta = 2.5 * 4.785/119.7 = 0.0999 and H = 0.590 < 0.6044; H =
0.6044 requires delta = 0.0823, i.e. log q = 152.7, 10^{66.32}. The
hostile check's figures are rough (its own section 4 item 5 says "in
spirit"); they are not reproducible from any variant I tried (first
order only, C = 2, l in place of log q) and were rightly not used. Its
10^{35} for lambda >= 8/9 (true value 10^{45.44}) and "A2 fails at
log q = 5 for C = 3" (lambda < 0 only on log q in (1.857, 4.536) at
C = 3) are also wrong, as CHANGES-251 records.

## 4. The three unlisted sites and the T-range (task item 4)

- **Remark 4.5(ii)**: correct (section 1). The old "vanishing margin
  q/X" would be false under the new choice; the batch had to touch it.
- **Lemma 4.4 Scope**: correct (section 1); the old "a power of q" was
  false under the new choice.
- **Section 1 footnote**: the pointer audit-242/scripts -> audit-25/scripts
  is right, since the new script lives there and the 2.4.2 script
  hard-codes the old lambda (CHANGES-251 says the 2.4.7 one also carries
  a pre-2.4.8 A8 form). See F4 for the rest of the footnote.
- **Uniformity in T, "take C >= A"**: A5 is log T < (1 - lambda) l +
  log pi (expand lambda l < log q - log 2 with l = log q + log T -
  log 2 pi: verified). With l > log q (T > 2 pi), (1 - lambda) l >
  C loglog q >= A loglog q = log (log q)^A >= log T. Correct, and the
  constraint is genuinely needed: at fixed C the admissible T-range of
  A5 is T < pi (log q)^{C}(1 + o(1)), so the old "far beyond polylog"
  range is lost, which the ledger records. Gates (a), (b) do not see
  lambda beyond lambda <= 1; the rate (log q)^{-eps} is the buffer at the
  lower endpoint; constants depending on (eps, A, C) is right since the
  leading coefficient is (2/3) C. Remark 1.3's "when C >= A" matches.

## 5. The Hua-Yang sentence (task item 5)

"Neither paper displays a rate at the Montgomery--Taylor constant;
[HY26b] quantifies every error term except the passage to the limiting
bandwidth, and after a check of uniformity in lambda, which it does not
make, its estimates give 0.6725... - O(loglog q/log q) at T =
(log q)^{2+eps}." Against J1-hua-yang-uniformity.md: section 4's last
bullet is almost this sentence word for word ("Neither paper displays a
rate at C_MT ... quantifies every error except the bandwidth limit ...
admits a q-dependent bandwidth after a uniformity check they do not
make; with that check, C_MT - O(log log q/log q) at T = (log q)^{2+eps}
follows from their estimates"); section 1 confirms HYC's only
unquantified step is the bandwidth limit, and section 3 that the check
is routine. HY26b is the companion arXiv:2609.27808 (bibitem at line
4079), which is the paper the note concerns. The sentence is accurate,
attributes the rate to their estimates, makes no priority claim and
does not mention our rate. One caveat the sentence inherits from the
source and does not state: the audit did not re-verify HY's proofs. That
is the normal reading of "its estimates give" and needs no qualifier.

## 6. Prose (task item 6)

prose_lint.py output for both files is identical to the HEAD baseline
(same four REPEAT lines and one NEARDUP in the article; same BLOCKLIST
hit "machinery" at a pre-existing review-package line and the same seven
REPEATs). No blocklist word enters with the batch. No coined term: C,
"the bandwidth", "the buffer term", "the congruence term", "the taper
terms" and "the leading term" are all pre-existing names. Register: the
new B.4 and D.5 paragraphs are proofs in the paper's own idiom; the
Section 1 ranking paragraph is dense with numbers but at the level of
the surrounding paragraph. Two small notes, neither a fix: the Section 1
sentence "For eps0 >= 1 the term ... exceeds the buffer term for all
large q; for eps0 < 1 the buffer term exceeds it for all large q" and
the Section 5 sentence "it exceeds the buffer charge for all large q
when eps0 >= 1 and is exceeded by it when eps0 < 1" say the same fact
twice (Rule 2); the Section 5 one is the ranking of the assembly and the
Section 1 one the error display, which was the pre-existing division of
labour, so I let it stand. The review package's item (8) is still
labelled "[Article, S5, verbatim.]" though it is a paraphrase (it was
one before the batch too); F3.

## 7. Mirrors and checker (task item 7)

python3 scripts/check_consistency.py: PASS, 0 failures, 3 warnings (the
pre-existing 1c-locality warnings at review-package lines 615, 906, 986,
1599); rule 1e compared 4 mirrored statements token by token. I also
read thmE and corbridge in both files in the diff: identical, including
the multline* split. lemRT and lemOD are untouched by the batch.

## 8. CHANGES-251 (task item 8)

The new section is accurate to the diff: I checked each of the 36
article sites and the review-package list against the hunks; the
numbers quoted match the script output and my recomputation; the
deleted-fact ledger classifies every deleted mathematical sentence I
found in the diff, and class (d) items are indeed retained in new form.
Two inaccuracies, neither in the J1 section itself:

- The opening paragraph (lines 5-7) still says "Theorem 1.1, Corollary
  1.2, Lemma 3.2, Lemma 4.4 and the statement of Lemma F are untouched;
  no admissibility condition and no threshold moves." After this batch
  Theorem 1.1, Corollary 1.2 and the Montgomery-Taylor theorem change in
  their rate, A2, A5 and A8 change as printed in Table 1, and every
  threshold of Table 2 moves. The J1 section's "supersedes the opening
  paragraph" sentence is a patch on a wrong summary; the summary should
  be right. F2.
- "lake build: success (8796 jobs)" and the tectonic page counts I did
  not re-run (docstring-only Lean change; not in my brief).

## 9. Fix list

**F1 (required).** latex/family-theorem.tex line 2269. Replace
`most $0.035$). Also imported are the archimedean uniformity of`
by
`most $0.026$). Also imported are the archimedean uniformity of`
(Appendix E now prints D_0/T <= 0.026; the Part II sentence cites those
values).

**F2 (required).** audit-25/CHANGES-251.md lines 5-7. Replace
```
statements of 2.5 that were false or unproved as printed. Theorem 1.1,
Corollary 1.2, Lemma 3.2, Lemma 4.4 and the statement of Lemma F are
untouched; no admissibility condition and no threshold moves.
```
by
```
statements of 2.5 that were false or unproved as printed, and (section
"J1: explicit rate" below) replaces the bandwidth 1 - 1/loglog q by
1 - C loglog q/log q with C >= 2 + eps0 fixed. The corrections touch
none of Theorem 1.1, Corollary 1.2, Lemma 3.2, Lemma 4.4 and the
statement of Lemma F; the bandwidth change alters the rate of
Theorem 1.1, Corollary 1.2 and the Montgomery-Taylor theorem, the
printed form of conditions A2, A5 and A8, and every threshold of
Table 2.
```
and in the J1 section (lines 192-195) replace
```
audit-25/J1-hua-yang-uniformity.md. This section supersedes the opening
paragraph of this file where it says that Theorem 1.1 and Corollary 1.2
are untouched and that no threshold moves: both statements change and
every threshold of Table 2 moves. Not committed; the article and the
```
by
```
audit-25/J1-hua-yang-uniformity.md. Not committed; the article and the
```

**F3 (optional).** latex/review-package.tex line 304. Replace
`\S\ref{sec:table}. \emph{[Article, \S5, verbatim.]}`
by
`\S\ref{sec:table}. \emph{[Article, \S5.]}`
(the item is a paraphrase of the article's Section 5, as the batch
already acknowledged for the regime remark at line 590).

**F4 (optional).** latex/family-theorem.tex lines 309-311 (the Section 1
footnote). Replace
`uniformity in $T$; the roots of conditions A1--A8 and the crossover`
by
`uniformity in $T$, both computed at the bandwidth of the versions through 2.5; the roots of conditions A1--A8 and the crossover`
(boundary-conditions-audit.md and proof-audit.md carry lambda = 1 -
1/loglog q and the 10^{170}-era thresholds; a reader sent there should
be told).

With F1 and F2 applied the batch is ready to commit.
