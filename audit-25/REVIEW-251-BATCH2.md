# Second reading of the last 2.5.1 batch (eleven hunks)

17 November 2026, 00:08 CET. Hostile second reader (Claude, a session
that did not write the batch). Object: `batch2.diff` (11 hunks) applied
to `latex/family-theorem.tex`; the working file was confirmed identical
to "before + diff". Line numbers are those of the working file. Every
number below was recomputed from the article's own definitions with
mpmath (20 to 40 digits, floating point, not interval arithmetic);
scripts `check1.py` to `check4.py` are in the session scratchpad
directory `review251b2`, outside the repository. The scratch copy of the
file compiles with tectonic (no overfull box, no undefined reference);
`scripts/check_consistency.py` PASS; `scripts/prose_lint.py` reports no
blocklist hit and no new repetition.

**Result.** No hunk is false as printed. Three hunks need rewording
(8, 10, and the sentence after 9), one hunk leaves a wrong digit
standing elsewhere that it now contradicts (9 against l. 3468), and one
hunk leaves two stale back-references (3 against l. 3613 and against
`review-package.tex` l. 787-788). Nothing bears on Theorem 1.1.

## Hunk 1 (l. 292, Section 1): `m(0.9) = 1.4111\ldots` — CORRECT

m(0.9) = 1/0.9 + 0.3 = 127/90 = 1.41111... The dots mark a truncation.
Nothing deleted.

## Hunk 2 (l. 307, footnote of Section 1): `m(0.9) = 1.41111\ldots` — CORRECT

Same number, five decimals. Agrees with hunk 1.

## Hunk 3 (l. 1342, Section 4): "chi-independent, depends on q only through L" — CORRECT, two stale references elsewhere

For the article's window (ramp of width w on each side, flat top equal
to 1) one has int phi^4 = L - 2w(1 - int_0^1 rho_B^4), so
b = 1 - 2w(1 - int_0^1 rho_B^4)/L: a function of w and L and nothing
else; at w = 1 a function of L alone. No character enters. L = lambda l
depends on q, so "depends on q only through L" is true and "q-independent"
was false. The Remark at l. 1356-1360 (interval and value 1 + O(1/L) are
flat-profile properties) agrees. Under the Montgomery-Taylor profile b
depends on (lambda, L); Section 4 runs at fixed lambda, so the clause
stays true there in the same frame.

Two sentences elsewhere still carry the withdrawn claim:

- **D.7, l. 3613-3615:** "In the limit $b$ remains $L$-, $q$- and
  $\chi$-independent". The limit value is independent of L, q, chi (at
  fixed lambda), but "remains" refers back to a property Section 4 no
  longer asserts. IMPROVE. Replacement:

  ```latex
  this value. The limit is independent of $L$, $q$ and $\chi$, and
  depends on $\lambda$ only through $\psi^*_\lambda$. It enters the upper bounds of
  ```

- **`latex/review-package.tex`, l. 787-788:** "$b := L^{-1}\int\varphi^4
  \in [1-2w/L,\,1]$ --- now defined, $L$-, $q$- and $\chi$-independent
  ---". This contradicts the corrected Section 4 on two counts (L and
  q). The earlier 2.5.1 batch withdrew "L-" in the article
  (BATCH-251-NOTES, "scope word L- withdrawn (false)") and the package
  kept it. Reported, not edited. Suggested text:
  `--- now defined, $\chi$-independent and dependent on $q$ only through $L$ ---`.

## Hunk 4 (l. 2594-2595, B.3 Step 6): `1/2\pi \le 0.15916`, `1/\pi \le 0.31831` — CORRECT

1/2pi = 0.1591549..., 1/pi = 0.3183098...; both printed values are
round-ups, so both inequalities hold. Lemma F(iv) uses them only as
upper bounds: they multiply the nonnegative l and L in
M(tau) + pi^{-1}(...)^{1/2}, and 0.15916 + 0.31831 = 0.47747 <= 0.4775.
The external report's claim that 0.31831 goes the wrong way is false.

## Hunk 5 (l. 3280, D.1(v)): `I_b^{-1}\e^{-4} = 2.6054\ldots` — CORRECT

I_b = 7.02985840660965...e-3 (recomputed by quadrature);
e^{-4}/I_b = 2.605406514... The bound after it stands:
4 x 2.6054065 = 10.42163 <= 10.43, and 2 x 2.6054065 x 2 + 2 x 10.42163
= 31.265 <= 31.3.

## Hunk 6 (l. 3494-3495, status clause of the Montgomery-Taylor theorem) — CORRECT in substance, IMPROVE the name

Checked against the three statements:

- Proposition 7.1 (G1): depends on the window through the envelope psi
  (C_2 by D.1(v), the Gevrey branch by D.4), through a <= 1 and through
  b in the main term (b/2pi)L^3 T l^2. No moment functional. "As stated,
  with the window constants" is accurate.
- Proposition 7.2 (G2): depends on the window through b only. Accurate.
- Proposition 7.3 (G3): (a), (b) are window-free; the bound
  |Phi(x)| <= 2/|x| survives by D.1(iv); item (c) names
  m(lambda_1) - m(lambda) = O(1/L), which for the variant is
  m*(lambda_1) - m*(lambda) = O(1/L), true because
  (m*)' = -(1/2)cot^2 theta is bounded on compact subsets of (0,1] and
  of the same sign as for the flat profile. This is the only place where
  D.5 enters the three propositions.

So the added clause is accurate and is needed for G3(c) only. The name
is the defect: D.5 is headed "the moment functional" and l. 1555 says
"the moment functional given in D.5"; "profile functional" first
appears here and is used once more in the Remark at l. 3501
(nonstandard-terminology rule). What replaces what is also sharper said
by the value. Replacement:

```latex
Propositions~\ref{prop:G1}--\ref{prop:G3} as stated, with $m^*$ of D.5
in place of $m$ and the window constants of D.6. The two constants above are those \cite{AF26}
```

## Hunk 7 (l. 3594, D.7): `a = 0.7636\ldots` at L = 6, lambda = 1 — CORRECT

Recomputed two ways (rescaled integral of D.7 and L^{-1} int
phi_MT^2 du directly): a = 0.76362745051... The later "a >= 0.7636
(L >= 6)" follows from the monotonicity stated in the same sentence
(integrand nondecreasing in L, nonincreasing in lambda on the support).
Neighbours recomputed and true: a = 1/2 at L = 2.37447 (printed
2.3745, a round-up, the safe direction); 1/a = 1.30954 <= 1.31 at
L = 6; (1 - 2/6) cos(1/sqrt 2) = 0.50683 >= 0.5068.

## Hunk 8 (l. 3621-3624, D.7 condition A7): "to first order", `\approx` — IMPROVE

The approximation sign is right; the label "to first order" is not.
Roots of A7 as printed in Table 1 (D_0 = (3 lambda/8)^2 (1+eps_0/4)^2 l^2,
lambda = lambda(q), T = (log q)^{2+eps_0}), in log10 q:

| eps_0 | C^2 = 6.56e8 | x 1.1025 (7.2324e8) | C^2 = 7.24e8 | shift, actual | shift, linearised | printed formula 16 log 1.05/(lambda eps_0), in log10 | 0.43/eps_0 |
|---|---|---|---|---|---|---|---|
| 0.5 | 361.31976 | 362.16817 | 362.17730 | 0.8484 | 0.8485 | 0.7965 | 0.86 |
| 1 | 169.44763 | 169.87853 | 169.88317 | 0.4309 | 0.4310 | 0.4073 | 0.43 |
| 2 | 77.13600 | 77.35325 | 77.35559 | 0.2173 | 0.2173 | 0.2101 | 0.215 |

The linearised (first-order) shift of the root agrees with the actual
shift to four digits. The printed formula is 6.1%, 5.5% and 3.3% below
it: it is the shift with lambda and the factor L D_0 log(qT) held
fixed, and its error is itself of first order in log kappa (relative
size about 32/(lambda eps_0 l) from the l^4 growth of the prefactor,
less the drift of lambda). So "to first order" claims more than the
formula delivers, and "i.e. 0.43/eps_0" is not what the formula gives
(0.40 to 0.42 over eps_0); 0.43 is the actual root shift.

Second point, in the unchanged display: the three printed roots
(362.17, 169.88, 77.35) are those of the constant 1.1025 x 6.56e8 =
7.2324e8. At the printed bound 7.24e8 they would round to 362.18,
169.88, 77.36. The text names both ("<= 7.24e8, a factor at most
1.1025"), so 77.35 is consistent with the second clause and not with
the first. The conclusion drawn (thresholds as quoted: 363, 170, 78) is
the same either way, and with the proved kappa <= 1.048722 the roots
are lower still (362.145, 169.867, 77.347 on the exact C_rho^2).

Replacement for l. 3619-3624 (display unchanged):

```latex
\emph{Condition A7.} Its constant becomes
$(C_\varrho^{\mathrm{MT}})^2 = \kappa_{\mathrm{MT}}^2 C_\varrho^2 \le
7.24\cdot10^8$, a factor at most $1.1025$. With $\lambda$ and the
factor $L\,D_0\log(qT)$ held fixed, the root rises by the amount that
restores the balance in $\e^{-\lambda\varepsilon_0 l/8}$,
$\Delta l = 16\log\kappa_{\mathrm{MT}}/(\lambda\varepsilon_0)$. The
roots of A7 recomputed with the constant $6.56\cdot10^8$ of Table~2
multiplied by $1.1025$ rise by
$\Delta\log_{10}q_0 \approx 0.43/\varepsilon_0$:
```

## Hunk 9 (l. 3637-3653, D.7 condition A8) — CORRECT as printed; one wrong digit elsewhere now contradicts it; the next sentence is stale

Rederived from the article's definitions (m = 1/lambda + lambda/3,
m* = (cot theta + theta)/sqrt 2, theta = lambda/sqrt 2, H = 2 - m,
H* = 2 - m*):

- m - m* = 1/(sqrt2 theta) + sqrt2 theta/3 - cot theta/sqrt2 -
  theta/sqrt2 = (1/sqrt2)(1/theta - theta/3 - cot theta). True.
- cot theta = 1/theta - 2 sum_{n>=1} zeta(2n) pi^{-2n} theta^{2n-1} on
  0 < |theta| < pi (the printed range 0 < theta < pi is right and
  contains (0, 1/sqrt2]); the n = 1 term is theta/3. Hence the bracket
  is 2 sum_{n>=2}, and the prefactor gives sqrt2 sum_{n>=2}. True;
  checked numerically at lambda = 0.01, 0.1, 0.5, 0.9, 1 to 30 digits
  (three expressions agree), and the expansion at theta = 0.3, 0.7071,
  2, 3.
- Every term is positive and increasing in theta, so "> 0" and
  "increases with lambda" hold on (0,1].
- H*(1) - H(1) = 0.00583403701274... : "0.0058340..." is right.
- (H*)'(1) - H'(1) = 0.01808841874...; ratio 3.1004978; e^{3.1004978}/
  log 10 = 9.6452. "3.1005" and "10^{9.65}" are right as approximations.
  The two forms named are the first-order expansions of H*(lambda(q))
  and H(lambda(q)) at lambda(q) = 1 - 1/log log q. Exact difference at
  log log q = 2, 3, 3.1005, 5: +0.00070, +0.00168, +0.00177, +0.00293;
  "the budgets do not cross" is right.
- "by D.5" is the right pointer: D.5 gives m_lambda(1) = 1/lambda +
  lambda/3, m*(lambda) and H* := 2 - m*.
- Deleted: the two linearisations printed as equalities and the
  "exactly when" display (false). Nothing true and needed is lost; the
  coefficient 0.684755 stays in D.5 and in the theorem.

Not correct elsewhere, and now visible:

- **D.5, l. 3468: "The gap $m(1) - m^*(1) = 0.0058341$".** The value is
  0.00583403701..., so 0.0058341 is neither its rounding nor its
  truncation, and it is the same number that hunk 9 prints 180 lines
  later as 0.0058340.... INCORRECT (old defect, exposed by this batch;
  the repository's own `window-hunt.md` l. 368 has
  0.0058340370127...). Replacement:

  ```latex
  $m(1) - m^*(1) = 0.0058340\ldots$ between the two limits is permanent.
  ```

- **The sentence after the edit, l. 3653-3658.** Still true: the A8
  roots recompute to 10^{7.835}, 10^{5.318}, 10^{4.401}, which are 354,
  164 and 73 orders below the A7 roots; the congruence term changes by
  ((1-2/L)/a_MT)^2 <= 1/0.7636^2 = 1.7150 <= 1.72. But "moves the
  budget $H$ by less than $0.02$" was the bound for the linearised
  difference, which could be negative; two lines earlier the text now
  proves that the budget rises, by at most 0.0058340.... The clause is
  true and no longer says what happens. With H* and a >= 0.7636 the A8
  roots become 10^{7.826}, 10^{5.313}, 10^{4.395}, slightly lower.
  IMPROVE. Replacement:

  ```latex
  $q \approx 10^{9.65}$; the budgets do not cross. The roots of A8 ($10^{7.84}$, $10^{5.32}$, $10^{4.40}$;
  Appendix~\ref{app:adm}) lie more than seventy orders of magnitude
  below the A7 thresholds, and the variant
  raises the budget and multiplies the congruence term by
  a factor at most $1.72$ for $q \ge 10^4$, so its
  thresholds are those of A7 above.
  ```

Style: the sentence on the first-order forms is not needed for A8. It
is kept here only because the theorem's own statement prints the larger
coefficient 0.684755 of 1/log log q, which invites the wrong comparison;
a terse referee may strike it. No blocklist word.

## Hunk 10 (l. 3794-3796, Appendix E) — IMPROVE

Compared with the display of Section 1 (l. 376-378):
2/3 - avg N^s_0/avg N <= (2/3 - H(lambda(q))) + 6D_0/T + O(1/log q),
that is, avg N^s_0/avg N >= H(lambda(q)) - 6D_0/T - O(1/log q). Signs
and terms of the new sentence agree; the O-term there contains the
taper terms, the congruence term, the trace error, the (R2) end effect,
the O(1/l) correction of the buffer and the super-polynomially small
terms, all O(1/log q), which agrees with Proposition 5.1's
"o(1) = O((log q)^{-eps_0}) + O(1/log q)". "Implied constant not
computed" agrees with l. 359-360 ("not effective as written ... the
implied constant of the (R2) end-effect term is not discharged").

Two defects of wording:

1. The edit deleted the object. The old sentence said what the
   expression is (the proportion); the new one says the display "gives"
   an expression, without saying that it is a lower bound for
   avg N^s_0/avg N. With a "- O(...)" term the direction is not
   readable from the expression.
2. "with an implied constant that is not computed, not $2/3$" runs two
   negations together; "not 2/3" reads as a statement about the
   constant.

Replacement for l. 3793-3797:

```latex
\emph{What the constant is at accessible $q$.} Theorem~1.1 is a
liminf statement. At a given $q$ the error display of
Section~\ref{sec:setup} bounds the proportion
$\avg N^{s}_{0}(T,2T)/\avg N$ from below by
$H(\lambda(q)) - 6D_0/T - O(1/\log q)$, not by $2/3$; the implied
constant is not computed. The approach to
$2/3$ is governed by $\log\log q$ alone:
```

## Hunk 11 (l. 3807, Appendix E): `1.7276\ldots\cdot10^{29} = 10^{29.237\ldots}` — CORRECT

H(lambda) = 2/3 - 0.01 at lambda = 0.98532772..., log log q =
68.155742..., log10 q = e^{68.155742}/log 10 = 1.72761605...e29 =
10^{29.2374472...}. Both truncations are right. The sentence around it
stays true: "log log q >= 68.16" is the round-up of 68.1557, and
e^{68.16}/log 10 = 10^{29.2393}, which "10^{10^{29.24}}" rounds. (The
neighbours, unchanged: 5.3723 printed 5.37, a round-down; 93.527 printed
93.53; 12.147 printed 12.15; 81904.126 printed 81904.13.)

## The same defect class, left unmarked (not in the batch)

Decimals still printed with an equality sign and no dots, found by a
search of the file, each recomputed:

- l. 3468: 0.0058341 — wrong, see hunk 9.
- l. 3737: "$(3/8)^2 = 9/64 = 0.1407$" — 9/64 = 0.140625 exactly; 0.1407
  is neither rounding nor truncation. Should be 0.1406... or 0.140625.
- l. 1548-1554: 0.6725007, 0.8362503 (twice), 0.3423775, 0.684755 —
  truncations (0.8362503518... would round to 0.8362504).
- l. 1359: 0.84923 (0.8492280..., a rounding); l. 3817: 0.3467
  (0.346688..., a rounding).

## `latex/review-package.tex`

Not edited in this batch (identical to the "before" copy). It quotes one
of the eleven passages: l. 787-788, the description of b, which now
contradicts Section 4 (see hunk 3). It does not quote m(0.9), the
B.3 Step 6 decimals, D.1(v), the status clause, a(6,1), the A7 or A8
paragraphs of D.7, or the Appendix E paragraph; its mentions of A8
(l. 482, 1487, 1508, 1514) and of the variant (l. 1428, 1460, 1581-1583)
do not carry the changed text. None of the four mirrored environments
is touched (checker rule 1e passes).

## Not checked

- Lemma F(iv)'s additive constant 1.34 and its range of q (only the two
  decimals of the hunk were checked).
- Whether Lemma 4.3's proof carries the general functional m_lambda(v)
  before evaluating, as D.5 says, and with it the variant's version of
  Proposition 7.3(c) beyond the O(1/L) estimate given above.
- The constants of D.2-D.4 (M_0, kappa_ramp, Xi_1, kappa_MT <= 1.048722)
  and the 15.5/L, 7.7/L of D.1(v); kappa_MT was used as printed.
- The rate constants 0.704570, 0.847935, 0.6429136 of D.5.
- The A8 roots with the prime part of Lemma 4.1 Step 3 (10^{8.37},
  10^{7.35}, 10^{8.35}); only the nominal form was recomputed.
- Interval certification: every number here is floating point.
- The built PDF in `latex/` was not rebuilt; the compile check was on a
  scratch copy.
- The cited sources (AF26, the source preprint) were not opened; no
  hunk turns on them.

## Round 2 (re-read of the follow-up edits)

17 November 2026, 00:12 CET. Same reader. Object: `batch3.diff`
(13 hunks in `latex/family-theorem.tex` against the state read above;
confirmed identical to "after-batch2 + diff") and the one edit in
`latex/review-package.tex` (confirmed to be its only difference from the
"before" copy). Read as new text. Numbers recomputed in `check5.py`
(same scratchpad directory, mpmath, 30 digits, floating point).
`scripts/check_consistency.py` PASS; `scripts/prose_lint.py` unchanged.
Line numbers are those of the working file after batch 3.

**Result.** All thirteen hunks and the review-package edit are true as
printed and agree with the rest of the article. One new observation
outside the diff: two dotted decimals of Appendix D are roundings, not
truncations.

1. **l. 1359, `0.84922\ldots`: CORRECT.** 1/2 + sin(sqrt 2)/(2 sqrt 2) =
   0.8492279993...; truncation.
2. **l. 1548-1554, dots added to 0.6725007, 0.8362503 (twice),
   0.3423775, 0.684755: CORRECT.** Values 0.67250070367...,
   0.83625035183..., 0.34237754270..., 0.68475508541...; all are
   truncations and agree with l. 3449-3452 and with the theorem.
3. **l. 3468, `0.0058340\ldots`: CORRECT** (0.00583403701...); now the
   same string as l. 3651.
4. **l. 3494-3495, status clause, "with $m^*$ of D.5 in place of $m$ and
   the window constants of D.6": CORRECT.** m is named only in
   Proposition 7.3(c); the other two propositions carry window constants
   only (first reading, hunk 6).
5. **l. 3613-3614, limit of b: CORRECT.** The limit
   (1/2)(1 + sin(sqrt2 lambda)/(sqrt2 lambda)) contains no L, q or chi.
   With the semicolon and the subject "$b$" restored, "enters the upper
   bounds ... as the factor $b \le 1$" refers to b and not to its limit;
   b <= 1 holds for the variant since 0 <= phi_MT <= 1 (D.1(ii)).
6. **l. 3619-3626, condition A7: CORRECT.** With lambda and
   L D_0 log(qT) fixed, multiplying the constant by kappa^2 is offset by
   e^{-lambda eps_0 Delta l/8} = kappa^{-2}, i.e.
   Delta l = 16 log kappa/(lambda eps_0), an identity. Table 2 is the
   table that carries the constant: its row eps_0 = 1 reads "with
   $C_\varrho^2 \le 6.56\cdot 10^{8}$ restored" (Table 1 gives only
   C_rho = 2e^{9/2}/I_b), and the three base roots it prints are those
   of 6.56e8 (361.31976, 169.44763, 77.13600; with the exact C_rho^2
   they are 361.3180, 169.4468, 77.1356, the same to two decimals). With
   6.56e8 x 1.1025 the roots are 362.16817, 169.87853, 77.35325: higher
   by 0.8484, 0.4309, 0.2173, i.e. 0.424/eps_0, 0.431/eps_0,
   0.435/eps_0, and they round to the displayed 362.17, 169.88, 77.35.
   The display is now consistent with the sentence that introduces it.
7. **l. 3658, "raises the budget by less than $0.006$ and multiplies the
   congruence term by a factor at most $1.72$ for $q \ge 10^4$":
   CORRECT.** H* - H is positive and strictly increasing on (0,1] with
   value 0.0058340... at lambda = 1, and lambda(q) < 1 for every q, so
   the increase is below 0.0058341 < 0.006 for every q with
   log log q > 1, in particular for q >= 10^4 (0.00094 at 10^4, 0.0031
   at 10^100, 0.0056 at 10^(10^30)). The factor bound needs L >= 6:
   at q = 10^4, L = 6.49 in the limit eps_0 -> 0 and larger for
   eps_0 > 0, and L increases with q; the factor is then at most
   1/0.7636^2 = 1.7150.
8. **l. 3739, `9/64 = 0.140625`: CORRECT** (exact).
9. **l. 3796-3800, Appendix E: CORRECT.** Same direction, terms and
   caveat as the display of Section 1; the notation
   avg N^s_0(T,2T)/avg N is the one of that display and of the
   abbreviation fixed at l. 275-277.
10. **l. 3821, `(9-\sqrt{69})/2 = 0.3466\ldots`: CORRECT, and the
    truncation is the right choice.** H_dist(lambda) = (3 - m(lambda))/2
    <= 0 exactly when lambda^2 - 9 lambda + 3 >= 0, i.e. for
    lambda <= (9 - sqrt 69)/2 = 0.346688... on (0,1]. The sentence
    states the threshold by its exact expression; at the former printed
    value 0.3467 the bound is positive (H_dist = 4.8e-5), so the rounded
    decimal overstated the vacuous range and the truncation does not.
11. **`latex/review-package.tex` l. 787-788, "now defined,
    $\chi$-independent and dependent on $q$ only through $L$":
    CORRECT**; agrees with Section 4, l. 1342. No mirrored environment
    is touched (checker rule 1e passes).

Outside the diff, same convention (dots mark a truncation), found by
listing every dotted decimal of the file and recomputing those of
Appendix D:

- **l. 3610, `0.8492280\ldots`**: the value is 0.8492279993..., so this
  is a rounding printed with dots. It now stands beside the
  `0.84922\ldots` of l. 1359; the two do not contradict each other in
  the digits shown, but as a truncation the string is wrong.
  Replacement: `0.8492279\ldots`.
- **l. 3308, `\pi/2 - 1/\sqrt2 = 0.863690\ldots > 4/5`**: the value is
  0.8636895456...; a rounding printed with dots. The inequality it
  serves holds. Replacement: `0.863689\ldots`.
- Recomputed and right as truncations: 0.70710..., 0.760244...,
  1.1564752..., 1.3274992963..., 0.6725007037..., 0.8362503518...,
  0.6847550854..., 0.9187253..., 0.7636..., 2.6054...

Not checked in round 2: the dotted decimals outside Appendix D and the
passages of this batch (l. 74, 558, 838, 2305, 2610, 3150, 3156); the
built PDFs were not rebuilt.
