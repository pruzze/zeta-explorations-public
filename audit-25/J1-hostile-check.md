# J1: hostile check of audit-25/J1-derivation.md

Date: 2026-11-19. Reader: Fable, hostile, against latex/family-theorem.tex
at commit 4cad27e (line numbers below refer to that file unless stated).
Nothing in the tex was changed. The candidate's own inventory was read
only after the independent grep of step 1.

## 0. Verdict

**CONFIRMED WITH CORRECTIONS.** With `lambda(q) = 1 - C loglog q/log q`,
`C >= 2 + eps0` fixed, the proof as written gives

    avg N^s_0/avg N >= 2/3 - (2/3) C loglog q/log q
                       - (27/32)(1+eps0/4)^2 (log q)^{-eps0} (1 + O(loglog q/log q))
                       - O(1/log q),

halved for distinct zeros, and the Montgomery--Taylor analogues with
`(H*)'(1) = 0.684755...` resp. half of it. No step fails. A5 is the only
constraint and it holds at `C = 2 + eps0` for every `q >= 20` with
`q/(2X) > pi` and `q/(2X) -> pi`. No implied constant depends on
`lambda`. The corrections are to the candidate's arithmetic in B.7 (its
exponents are wrong by `2 + eps0`, harmlessly), to its threshold
estimate for A7 (not "slightly" lower: 10^{313}, 10^{148}, 10^{71}), to
the resolution of its UNCERTAIN item (resolved: uniform), and to its
change list (eight tex sites, the review-package mirror at thirteen
sites, and one Lean docstring are missing). Details in sections 2--4.

## 1. Independent inventory of where lambda enters

Grep of `lambda`, `1-\lambda`, `\log X`, `X :=`, `\lambda l` gives 254
hits; the ones with content, grouped by consumer, with the candidate's
row number in brackets:

- 215-216 definition; `X = e^{lambda l}`, `L = lambda l` [1, 2].
- 1013-1075 Cor 4.5: `D_0 = (3 lambda/8)^2 (1+eps0/4)^2 l^2`,
  `X^{1/2} e^{-2c sqrt D_0} = e^{-lambda eps0 l/8}`; the rounding
  `lambda >= 8/9` (1063-1069) and `lambda >= 1/2` (1073-1075) [2, 3].
- 1193-1214 trace Step 3-4: `sqrt X/q <= q^{-1/2} T^{1/2}` from
  `lambda <= 1` [4].
- 1311-1322 Lemma 4.3: `lambda_1`, `m(lambda_1) - m(lambda)`, and the
  sentence "H(lambda_1(q)) = 2/3 - O(1/loglog q) stands unchanged"
  [5 -- the sentence is not in the candidate's change list].
- 1380-1390 Lemma 4.4 scope, 1399-1408 rate, 1437 `L < log(q-1)`,
  1448-1450 [1, 6].
- 1491-1541 assembly, 1558-1577 "rate of the o(1)", 1579-1588 import
  convention, 1592-1661 Prop 6.1 [12, 13, 14, 16].
- 1698 `sqrt X = (qT)^{lambda/2}` (convergence only) [--].
- 1905-1914, 1960-1967 Prop G3(c): "absorbed by the O(1/loglog q)",
  "a factor ~ 60 below" [not in the candidate's list].
- 2406, 2511-2513, 2537-2539 Lemma F hypothesis and Step 4 remark [8].
- 2594 `L = lambda l <= l` in F(iv) [10].
- 2597-2611 B.4; 2997-3009 B.7 comparison [7, 9].
- 3221-3233, 3285, 3315-3320, 3339, 3374, 3416-3458 Appendix D:
  `theta = lambda/sqrt2 <= 1/sqrt2`, the Leibniz factor
  `(sqrt2 lambda/L)^j`, `A <= 1.767767/L`, `kappa_MT`, `m*(lambda)`, the
  ramp constants at `lambda = 1` and `0.9`; 3466-3467 "a full logarithm
  below" [not in the list]; 3471, 3486-3489 Theorem 1.1-MT; 3586-3600,
  3607-3614, 3618-3660 D.7 [18 is Part II, unrelated].
- 3667-3821 Appendix E: A2, A3 (`L >= 4`), A5, A6, A7, A8, roots,
  accessible q; 3823-3879 uniformity in T [15, 16, 17].

The candidate's 18 rows cover every consumer I found. Its "Uniform in
lambda?" column is right in every row. What it lists incompletely is the
set of *sentences* that mention the old rate (section 4 below).

## 2. The attack, item by item

**(1) lambda-dependent implied constants.** None. The window constants
`C_rho = 2e^{9/2}/I_b`, `c_rho = 2/3`, `C_2 <= 31.3`, `Psi_0 <= 4 +
2 log(C_2 L/4)` (2677-2682) are functions of `h`, `rho_B` and `w = 1`;
the ramp has fixed width, so the Gevrey chain of Appendix A never sees
`L` except through the support, and never sees `lambda`. The tail
(849-990) is stated for `1 <= D_0 <= T/4` with `A_0` absolute; its
`lambda`-dependence is the identity at 1035-1039, exact in `lambda`.
The end effects (2733-2815) use `L <= l` and `bar B_I <= l/2` for
`l >= 63`; the ratio `C_2 L^3 l^2 (log L)(log T)/((b/2pi) L^3 T l^2)`
cancels `L`. The Montgomery--Taylor product window (3221-3399) is
stated for all `lambda in (0,1]`, `L >= 6`, with `theta <= 1/sqrt2`
bounding every Cauchy disc; `kappa_MT <= 1.05`, `a >= 0.5068`,
`C_rho^MT <= 2.7e4` are uniform. The only object that degenerates as
`lambda -> 1` is `1/(1 - lambda)`, and it occurs nowhere: the place the
source needs it (its OFF/DIAG, HowFound pp. 45, 48) is not imported;
the family analogue is B.7's `O_1` with the explicit constant 6.3 and
no `lambda` (2974-2980). Confirmed.

**(2) A5 at `C = 2 + eps0`.** Recomputed. `X < q/2` iff
`lambda l < log q - log 2` iff `delta l > log T - log pi`
(using `l = log q + log T - log 2pi`). With `delta = C LL/log q`,
`LL := loglog q`, and `l/log q = 1 + ((2+eps0)LL - log 2pi)/log q`,

    log(q/(2X)) = (C - 2 - eps0) LL + log pi + C LL ((2+eps0)LL - log 2pi)/log q.

At `C = 2 + eps0` the first term vanishes and the third is positive as
soon as `(2+eps0) LL > log 2pi`, i.e. `q >= e^3`; so `q/(2X) > pi` for
every `q >= 20`, and `q/(2X) -> pi` since the third term is
`O(LL^2/log q)`. Numerically at `log q = 3, 10, 100, 833, 10^6` and
`eps0 = 0.5`: `q/(2X) = 7.2, 30.0, 9.57, 4.25, 3.145`. The candidate's
"holds for all large q iff C >= 2 + eps0" and the limit `pi` are both
right; the stronger statement is that it holds for all `q >= 20`, so
A5's size half has no root at all. For `C > 2 + eps0` the margin is
`(C-2-eps0) LL + log pi`, unbounded. Confirmed. Note that at
`C = 2 + eps0` one has `X/q -> 1/(2pi)`: `X` is of the order of `q`, not
`o(q)` by a polylog. Nothing in the proof needs more than `X < q/2`
(checked: trace Step 3(i) counts `n ≡ 1 (q)`, `1 < n <= X`, which is
empty; Lemma 4.3's `q^j` term is void for `X < q`; Lemma 4.4 and
Lemma F use only `X < q/2`; Prop G3(a) uses B.3 Step 0, `X < q/2`).

**(3) Lemma F Step 4.** The dropped term `-(q-2)^{-1}|sum Lambda(n)
n^{-1/2-i tau}|^2` is `O(X log^2 X/q)`; at `C = 2 + eps0` that is
`O(log^2 q)`, not `o(1)`, and it is `o(1)` only for `C > 4 + eps0`
(which is where J1's `4 + eps0` came from). Every use of Lemma F
checked: (R2) at 1709-1714 and B.6 at 2736-2742 use F(iv) as an upper
bound on `bar B`; Lemma 4.3 at 1336 and D.5 use F(iii)'s diagonal
`sum Lambda^2/n = L^2/2 + O(L)`, which is the diagonal itself; B.7 at
2895-2897 and 3039-3043 cite Step 4 only for the *sign* of the slice
term; the Lean `BbarBound` is F(iii), an upper bound. The phrase
"asymptotically an equality with the diagonal" (2539) has one
occurrence and no consumer. The candidate is right. Its first proposed
rewording ("add C > 4 + eps0 as hypothesis of the remark") is odd for a
remark about the theorem's own parameter; the second,
"the dropped term is O((log q)^{4+eps0-C})", is the one to use.

**(4) B.7 needs only `X/(qT) -> 0`.** The ratios are
`|O_1|/bar M << X/((q-2) T l)` and `|O_2|/bar M << X/((q-2) T l^2)`
(2992-2996), so `X/(qTl) -> 0` suffices, weaker still. For the rate,
`X/(qT) = (2pi)^{-lambda} exp(-delta log(qT)) = (2pi)^{-lambda}
(log q)^{-C} (1+o(1))`, hence

    |O_1|/bar M << (log q)^{-C-1},   |O_2|/bar M << (log q)^{-C-2}.

The candidate prints `(log q)^{-C-3-eps0}` and `(log q)^{-C-4-eps0}`
(its row 7 and its change 4). That is wrong by the factor `T`: it has
taken `X/q`, not `X/(qT)`, to be `(log q)^{-C}`, whereas
`X/q = (log q)^{2+eps0-C}/(2pi) (1+o(1))`. Numerically at `eps0 = 0.5`,
`C = 2.5`, `log q = 10^4`: `X/(qTl) = (log q)^{-3.70}`, converging to
`-3.5 = -C-1`. The correct exponents are at least `3 + eps0` for
`C >= 2 + eps0`, inside the `O(1/log q)`; the conclusion is unchanged.
CORRECTION.

**(5) The buffer term.** `6 D_0/T = 6 (3 lambda/8)^2 (1+eps0/4)^2
l^2/(log q)^{2+eps0} = (27/32) lambda^2 (1+eps0/4)^2 (l/log q)^2
(log q)^{-eps0}`, matching 380-381. With `lambda^2 = 1 - 2 delta +
delta^2` and `(l/log q)^2 = 1 + 2((2+eps0)LL - log 2pi)/log q + ...`
the `(1+o(1))` is explicitly `1 + O(LL/log q)`, plus the `O(1/l)` of
Prop 6.1(d). The charge 6 = 4 (through `2 N_chi(I')`) + 2 (return) is
at 371-374 and 3772-3775; the distinct-zero charge is 3. Confirmed; the
`o(1)` should be written as `O(loglog q/log q)`.

**(6) "lambda fixed" anywhere.** Sections 2-4 are stated at fixed
`lambda` (218-223) and specialised in Section 5 through Prop 6.1, whose
proof (1630-1662) I re-read item by item under the new choice: (a)
`lambda`-free; (b), (c) A5; (d) Riemann--von Mangoldt on intervals of
length `D_0`, with `lambda^2 <= 1`; (e) Cor 4.5 with the exact factor
`e^{-lambda eps0 l/8}`, needing `lambda >= 1/2`, now true for
`log q >= 2 C LL`; (f) `lambda`-free; (g) Taylor at 1, with the new
`delta`; (h) `a, b, J_T`, `m(lambda_1) - m(lambda)` exact in `lambda`.
The remaining `o(1)`'s are explicit: 1503 (`theta_0 sqrt(Tl)`), 1650-1655
(R3/R4, `O(log L/(LT))`, `1 + O(l^{-2})`). The "import convention"
paragraph (1579-1588) names fixed `lambda` as the source's hypothesis
and correctly says it enters only through Prop 6.1. Lemma 4.4 Remark
(ii)'s fixed-`lambda` divisor bound is not used. The limit in Lemma 4.3
(1320-1322) is `H` being `C^1` at 1, valid for any `delta -> 0`. No
step takes a limit at fixed `lambda`. Confirmed.

**(7) D.5 ramp constant (the candidate's UNCERTAIN).** Resolved:
uniform. `m_lambda(v)` (3416-3417) is a rational function of the three
integrals `int v`, `int v^2`, `iint |s-s'| v v'` with denominator
`lambda (int v)^2 >= (1/2)(0.9187)^2` for `lambda in [1/2, 1]`
(`int psi*_lambda = sqrt2 sin theta/lambda` is decreasing in `lambda`,
3586-3589). The ramp replaces `v = psi*_lambda` by `psi*_lambda
rho(Ls)^2` on two intervals of `s`-length `1/L`, where `0.76 <=
psi*_lambda <= 1`, so each integral moves by at most `2/L` times a
bound independent of `lambda`, and the first-order coefficient
`c(lambda)` is a continuous function of `lambda` (it is the derivative
of a rational function of `theta` and of `int_0^{1/L}`-type moments).
Hence `m_lambda(phi_MT^2) = m*(lambda) + c(lambda)/L + O(L^{-2})`
uniformly for `lambda in [1/2, 1]`, and `c(lambda(q)) -> c(1) =
0.704570`. The text (3455-3458) gives `c` at two points only and should
state the uniformity in one sentence. Not an obstruction.

**(8) Changes missed.** See section 4.

## 3. The rate, re-derived in two lines

`2/3 - H(1-delta) = (2/3) delta + delta^2 + O(delta^3)` (checked:
`-4/3 + (1 + delta + delta^2) + (1-delta)/3 = (2/3)delta + delta^2 +
...`). With `delta = C LL/log q` the chain at 1517-1521 gives the
display of section 0; the `O(1/log q)` collects `a, b, J_T`,
`m(lambda_1) - m(lambda)` (all `O(1/L)`, `1/L <= 2/log q`), the trace
error `(log q)^{-1-eps0}`, the congruence term `(log q)^{-3-eps0}`, the
(R2) term, and now `O_1, O_2` at `(log q)^{-C-1}`. Nothing is of order
`LL/log q` except `H`. The MT variant: `H*(1) - H*(1-delta) =
(H*)'(1) delta + O(delta^2)`, `(H*)'(1) = (1/2) cot^2(1/sqrt2)` (3445,
3452). Distinct zeros: `5/6 - H_dist = (1/2)(2/3 - H)` (410-411).
Corollary 1.2: the `sqrt Q` split gives `loglog(sqrt Q)/log(sqrt Q)
<= 2 LL(Q)/log Q`; a factor 2, as the candidate says. The leading
coefficient is `(2/3)(2 + eps0)` at the smallest admissible `C`, and
a `q`-dependent `C -> 2 + eps0` buys nothing. Confirmed.

## 4. Corrections to the candidate

1. **B.7 exponents** (its row 7, change 4): `(log q)^{-C-1}` and
   `(log q)^{-C-2}`, not `-C-3-eps0` and `-C-4-eps0`; and
   `X/q -> 1/(2pi)` at `C = 2 + eps0`, not `(log q)^{-C}`. The sentences
   at 1558-1565, 1650 and 3001-3009 must say `(log q)^{-C-1}`.
2. **A7 thresholds** (its row 16, change 9): not "slightly lower".
   Recomputed with the paper's own condition
   `C_rho^2 L D_0 log(qT) e^{-lambda eps0 l/8} <= 1` (my code reproduces
   the printed roots `10^{361.32}, 10^{169.45}, 10^{77.14}` exactly at
   the old `lambda`): at `C = 2 + eps0` the roots are `10^{313.0}`,
   `10^{147.5}`, `10^{70.5}` for `eps0 = 0.5, 1, 2`. Table 2, the
   abstract's `q_0` values (353-354), the Corollary 1.2 squares
   (3789-3792) and D.7's shifted roots (3627-3634) all move.
3. **A2 and A3 acquire roots** (its row 16 says only "recompute"):
   `lambda > 0` iff `C LL < log q`, false at `log q = 5` for `C = 3, 4`;
   `L >= 4` fails at `log q = 10`, `C = 4` (`lambda = 0.079`,
   `L = 1.4`). Both roots stay far below A7's; they must be stated.
4. **A5 paragraph** (3732-3736): the size half now holds for every
   `q >= 20` at every `eps0`; the `eps0 = 2` failure window
   `log q in [7.06, 32.18]` and the criterion `eps0 < 1.50981` disappear.
5. **Accessible q** (its row 16 gives one number): at the new
   thresholds `H = 0.653, 0.634, 0.574` (`eps0 = 0.5, 1, 2`), against
   `0.54, 0.52, 0.49` printed at 3803-3812 in spirit; Sono's `0.6044`
   is reached near `q ~ 10^{52}` at `C = 2.5` rather than `10^{81905}`.
   The paragraph must be rewritten, not patched.
6. **D.5** (its section 3): the UNCERTAIN item is resolved as in (7)
   above; add one sentence at 3455-3458.
7. **Missing tex sites** (its list of 13): 1073-1075 (the `lambda >=
   1/2` threshold `q >= e^{e^2}` becomes `log q >= 2 C LL`); 1067-1068
   ("larger threshold than any other in this paper" is false under the
   new choice: `lambda >= 8/9` iff `log q >= 9 C LL`, about `10^{35}`
   at `C = 2.5`); 1319-1322 (Lemma 4.3: "`2/3 - O(1/loglog q)` stands
   unchanged"); 1913-1914 and 1965-1967 (Prop G3(c): "absorbed by the
   `O(1/loglog q)`", "factor ~ 60 below" becomes a factor
   `C LL (2/3)/((2 log 2 - 1)(2/3)) ~ 30` at `log q = 100`, `C = 2.5`);
   3466-3467 ("a full logarithm below the theorem's `O(1/loglog q)`"
   becomes a factor `loglog q` below); 1570-1577 (the ranking of the
   buffer against the taper block must add the leading term); 441-446
   and 457 (Corollary 1.2's constant is also called `C`; rename one).
8. **review-package.tex** (its change 13 names only thmE): the mirror
   carries the old choice at 71, 77, 123 (thmE, rule 1e), 287-293,
   309, 453, 472, 583, 621, the uniformity table 892-934 (in particular
   912-915 "beating every power of log q"), 1032, 1287, 1398. lemOD
   (414-430) is unaffected: the Scope paragraph is outside the
   environment.
9. **Lean**: no statement encodes `1 - 1/loglog q`. `Hfun_endgame`
   (lean/ZetaGap/ZetaGap/FamilyTheorem.lean:76-83) is
   `H(1-delta) >= 2/3 - 2 delta` for `0 <= delta <= 1/2`, generic in
   `delta` and usable as is (it gives the constant 2 in place of 2/3,
   the right order); only its docstring (73-75) names
   `delta = 1/loglog q`. `Upstream/Statement.lean:180` is the AF
   statement, unrelated. The thresholds are computed in
   audit-247/scripts/chainD_recompute.py, which hard-codes the old
   `lambda` and must be rerun.
10. **Statement hygiene**: the theorem must say "for fixed `eps0 > 0`
    and fixed `C >= 2 + eps0`, implied constants depending on
    `(eps0, C)`"; the `(1+o(1))` of the buffer term is
    `1 + O(loglog q/log q)`.

None of these touches a step of the proof. The candidate's conclusion
(ii), its constraint `C >= 2 + eps0`, its leading coefficient
`(2/3)(2 + eps0)`, its reading of Lemma F Step 4, and its
`lambda`-uniformity table stand.
