# J1: the improved rate, derived against family-theorem.tex (2.5.1-draft)

Date: 2026-11-19. Reader: Fable, hostile, on judgement J1 of
repositioning/HUA-YANG-COMPARISON.md (line 48). All line numbers refer
to latex/family-theorem.tex at commit 4cad27e. This is a candidate;
another reader will try to refute it. Nothing in the tex was changed.

## 0. Verdict

**(ii): the improved rate follows after specific, local changes.**
No step fails. The claim in J1 is correct in its conclusion but wrong
in its inventory of constraints: it lists three consumers that force
`C > 4 + eps0`; only one of them (A5) is a real constraint, and it
forces only `C >= 2 + eps0`. The rate justified from the text, with
`lambda(q) = 1 - C log log q / log q` and any fixed `C >= 2 + eps0`, is

    avg N^s_0(T,2T) / avg N  >=  2/3 - (2/3) C loglog q/log q
                                  - (27/32)(1+eps0/4)^2 (log q)^{-eps0}(1+o(1))
                                  - O(1/log q),

i.e. `2/3 - O(log log q/log q + (log q)^{-eps0})`, the implied constants
depending on `eps0` (and on `C`) only. For distinct zeros every term is
halved. The `O(1/log q)` is the taper block (`a`, `b`, `J_T`,
`m(lambda_1) - m(lambda)`) with the explicit coefficients the paper
already prints. For the Montgomery--Taylor variant the same holds with
`0.6725007...` in place of `2/3` and `(H*)'(1) = 0.684755...` in place
of `2/3` as the coefficient of `C log log q/log q`; and `0.8362503...`
with half of that for distinct zeros.

## 1. Every consumer of lambda, with the constraint and the error

Setup: `lambda = lambda(q) := 1 - 1/log log q`, `L = lambda l`,
`X = e^L = (qT/2pi)^lambda` (line 215-216). So `1 - lambda` enters only
through `X`, `L`, `D_0` and `H`. Below, `delta := 1 - lambda`, and the
proposed choice is `delta = C log log q/log q`.

| # | Lines | What depends on lambda | Constraint on delta | Error contributed | Uniform in lambda? |
|---|---|---|---|---|---|
| 1 | 114, 1363, 1380-1386, 2406, 2597-2611, 3699-3700 | **A5**: `X < q/2`, i.e. `lambda l < log q - log 2`. Consumers: Lemma offdiag (classes `m = +-n` empty, one partner per `m`, `L < log(q-1)` at 1437), Lemma F Step 2 (2511-2513), Prop G3(a) (1924-1929), (R6) (1769-1775), trace Step 3(i) (1182-1185) | `delta * l > log(T/pi)`, i.e. `delta > ((2+eps0) loglog q - log pi)/l`. With `delta = C loglog q/log q`: holds for all large `q` iff `C >= 2 + eps0` (at `C = 2+eps0` exactly, `q/(2X) -> pi`; checked numerically at `log q` in `[3, 10^4]`, `eps0` in `{0.5, 1, 2}`) | none once it holds; the classes are empty | yes: a size condition only |
| 2 | 1013-1049 | **Cor 4.5**: `D_0 = (3 lambda/8)^2 (1+eps0/4)^2 l^2`, and `X^{1/2} e^{-2c sqrt(D_0)} = e^{-lambda eps0 l/8}` | none | `theta_0 << l^4 (qT/2pi)^{-lambda eps0/8}`; super-polylog for every `lambda >= 1/2` (line 1073-1075) | yes: the cancellation is an identity in `lambda`; the constants `C_rho`, `c_rho` are window constants (A.1-A.3, lambda-free) |
| 3 | 1063-1069 | Cor 4.5(ii): the rounding `(qT)^{-lambda eps0/8} <= q^{-eps0/9}` uses `lambda >= 8/9` | `delta <= 1/9` | none (only the rounded display) | yes; with the new choice it holds once `log q/loglog q >= 9C`. Not a constraint on `C`; J1's "needs lambda >= 8/9" is a threshold, not a condition |
| 4 | 1198-1214 | Trace, Step 4: `sqrt X/q <= q^{-1/2} T^{1/2}` | `lambda <= 1` | `T_q << l/T + q^{-1/2+o(1)}` | yes (line 1212-1214 says so, and the bound uses only `lambda <= 1`) |
| 5 | 1311-1322, 1332-1336, 1619-1623 | Lemma diag: `lambda_1 = L/ell_{1,chi}`, `m(lambda_1) - m(lambda) = (2log2-1)/L (1 - lambda lambda_1/3)`; `J_T = 1/3 + O(1/L)`; `a, b = 1 - O(1/L)` | none | `O(1/L) = O(1/log q)`, explicit identity and sandwich | yes: exact identity, sandwich `1_[-L/2+w, L/2-w] <= phi^2 <= 1_[-L/2, L/2]` |
| 6 | 1399-1408, 1448-1450, 1602-1604, 3721 | Lemma offdiag normalised: `8 pi^2 (lambda l + 2)/(a^2 lambda l^2 T)` | `lambda` bounded below (A2) | `(log q)^{-3-eps0}` | yes |
| 7 | 1558-1565, 1650, 2537-2539, 2997-3009 | **The X/q-type terms**: B.7's `|O_1|/M <= X/((q-2) T l)`, `|O_2|/M <= X/((q-2) T l^2)`, the (R6) cross terms `l sqrt X/(q-2)`, the trace prime part. The text says all are `O(exp(-(1+o(1)) log q/loglog q))` | none for `o(1)`; `C >= 0` suffices for `<= 1/log q` | `X/(qT) = (2pi)^{-lambda}(qT)^{lambda-1} = (log q)^{-C(1+o(1))}`, so `O_1/M << (log q)^{-C-3-eps0}`, `O_2/M << (log q)^{-C-4-eps0}`; cross terms and trace prime part `q^{-1/2+o(1)}` (use only `lambda <= 1`) | yes: every bound is explicit in `X`, `L`, `q`, `T` (constants 6.3 and 2 at 2977, 2925). The "faster than every power of log q" sentences become "`(log q)^{-C}`" and must be rewritten |
| 8 | 2529-2540 | Lemma F Step 4: the dropped term `-(q-2)^{-1} |sum Lambda(n) n^{-1/2-i tau}|^2 = O(X log^2 X/q)` "is o(1) at the parameter choice" | `C > 4 + eps0` for that *remark* | none: the term is dropped by sign for the upper bound (2530-2532), and Lemma F(iii)-(iv) are used only as upper bounds in (R2)/B.6 (2816: "no step uses a per-character pointwise bound"). The "asymptotically an equality with the diagonal" at 2539 is consumed nowhere (grep: single occurrence) | yes. **This is where J1's `4 + eps0` comes from, and it is not a constraint on the theorem.** Marked UNCERTAIN only to the extent that the remark is wanted as a true sentence; then `C > 4 + eps0` or the sentence is reworded |
| 9 | 1682-1690, 2985-3009 | B.4 (2597-2611) and (R1)'s "`X/q -> 0` at `lambda < 1`" | B.4 is A5 (item 1). (R1)'s `o(main)` is item 7 | see items 1, 7 | yes. J1 lists "B.4, B.7" as needing `(log q)^{4+eps0}`; they need `C >= 2+eps0` and `C >= 0` respectively |
| 10 | 1796-1819, 2733-2815 | (R2) end effects: `(2+eps0)(loglog q)^2 (log q)^{-(2+eps0)}` | none | as stated | yes: uses `L <= l` only; `C_2` and `Psi_0` are window constants |
| 11 | 1733-1736, 1651-1655 | (R3) archimedean square `1/lambda`, errors `O(log L/(LT))` and `1 + O(l^{-2})` | none | as stated | yes |
| 12 | 1500-1510, 1605-1610 | Buffer `6 D_0/T`, `D_0/T = (3 lambda/8)^2(1+eps0/4)^2 (l/log q)^2 (log q)^{-eps0}` | none | `(27/32)(1+eps0/4)^2 (log q)^{-eps0}(1+o(1))` | yes; the `lambda^2` only helps as `lambda -> 1` |
| 13 | 1536-1541, 1617-1618, 1655, 366-371, 3802 | `H(lambda) = 2 - 1/lambda - lambda/3`: `2/3 - H(1-delta) = (2/3) delta + delta^2 + O(delta^3)` | none | `(2/3) C loglog q/log q + O((loglog q/log q)^2)` | yes: Taylor at 1 |
| 14 | 1579-1588 | "Import convention": source statements imported in fixed-`lambda < 1` form; the HowFound "OFF/DIAG = O(1/L) only for fixed lambda" remark | none here | none | **The one place that names "fixed lambda" as a hypothesis.** It concerns the source's single-zeta off-diagonal, whose family analogue is B.7's `O_1` with the extra `1/(q-2)` (item 7). The paper does not import that `O(1/L)`; it derives `O_1` itself with explicit constants. The paragraph's own conclusion (fixed-`lambda` imports enter only through Prop 6.1) is correct and survives the new choice |
| 15 | 850-859, 887-891, 3694-3696 | Lemma tail Step 1: `1/a <= 2` needs `L >= 4` (A3) | none (threshold) | none | yes |
| 16 | 3691 (A2), 3699 (A5), 3712-3713 (A7), 3721-3722 (A8), 3731-3781 (roots), 3795-3821 | Admissibility table and thresholds, computed at `lambda(q) = 1 - 1/loglog q` | A2: `lambda > 0`; A5: item 1; A7: `C_rho^2 L D_0 log(qT) e^{-lambda eps0 l/8} <= 1`; A8: budget `< H(lambda(q))` | numerics only | A7 improves (larger `lambda` in the exponent; `L D_0` grows by `< 3%`): thresholds drop slightly. A8 improves (larger budget). A5's sufficient condition `log q > (2+eps0) LL^2` is replaced by `C >= 2+eps0`, which holds for all `q`. The "accessible q" paragraph changes materially: at `log q = 833`, `2/3 - H = 0.014` (new, `C = 2.5`) against `0.125` (printed). Crossover: the new choice is *worse* than the old for `log q <~ 30-50` (irrelevant above the thresholds) |
| 17 | 3823-3879 | Uniformity-in-T observation: A5 is "`log T < l/loglog q + log pi`" | with the new choice, A5 reads `log T < delta l + log pi`, so `T <= (log q)^A` needs `C >= A` | none | yes; the observation's range `(log q)^{2+eps} <= T <= (log q)^A` survives with `C >= A` |
| 18 | 2070-2273 | Part II, `lambda in (1,2)` | unrelated parameter | -- | not a consumer of `lambda(q)` |

Implied constants that might depend on `lambda`: I found none. The
window constants `C_rho`, `c_rho`, `C_2`, `Psi_0`, `kappa_MT`, `M_0`
are functions of `h`, `rho_B`, `w = 1` and (for MT) of `theta <= 1/sqrt2`
only (A.1-A.3, D.1-D.4); the Gevrey chain never sees `lambda`. There
is no `1/(1-lambda)` factor anywhere: the family average removed the
one place the source needs `lambda < 1` fixed (its `OFF/DIAG`, item
14), and the Fourier-support condition is the bandwidth `X < q/2`
(item 1), a size condition with no constant attached.

## 2. The derivation of the rate, assembled

With `C >= 2 + eps0` fixed and `q >= q_0(eps0, C)`:

1. A5 holds (item 1). Hence Lemma offdiag, Lemma F, Prop G3(a), (R6)
   and trace Step 3(i) hold as written, with their stated bounds.
2. The chain of Section 5 (lines 1517-1520) gives
   `avg s_1/avg N >= H(lambda) - E`, where `E` is the sum of: tail
   passage `O(theta_0 sqrt(Tl))` (item 2, super-polylog); buffer
   `6 D_0/T` (item 12); trace `O(l/T)` (item 4); congruence
   `(log q)^{-3-eps0}` (item 6); (R2) `(log q)^{-2-eps0}(loglog q)^2`
   (item 10); (R3)/(R4) `O(log L/(LT))` (item 11); B.7 and cross terms
   `(log q)^{-C-3-eps0}` and `q^{-1/2+o(1)}` (item 7); taper block
   `O(1/L)` (item 5). The largest are `6D_0/T` and the taper block.
3. `H(lambda(q)) = 2/3 - (2/3) C loglog q/log q - O((loglog q/log q)^2)`
   (item 13).
4. Return from `I'` to `(T,2T]`: inside `6D_0/T` already.

So `avg N^s_0/avg N >= 2/3 - (2/3) C loglog q/log q - (27/32)(1+eps0/4)^2
(log q)^{-eps0}(1+o(1)) - O(1/log q)`. The distinct-zero chain
(1522-1538) halves each term. Prop 6.1 as written (1592-1628) holds
with (g) replaced by the expansion in step 3 and the "faster than every
power" sentence of its proof (1650) replaced by `(log q)^{-C-3-eps0}`;
its conclusion `o(1) = O((log q)^{-eps0}) + O(1/log q)` is unchanged.

Which term dominates depends on `eps0`: for `eps0 < 1` the buffer
`(log q)^{-eps0}`; for `eps0 >= 1` the term `C loglog q/log q`. The
claim's form `O(loglog q/log q + (log q)^{-eps0})` is right, and the
`(log q)^{-eps0}` part cannot be dropped from it. Choosing `C` as a
function of `q` (e.g. `C -> 2 + eps0` from above) buys nothing beyond
the constant `(2/3)(2+eps0)`.

Corollary 1.2 (437-472): the proof uses `eps_q <= C'/loglog q` only
through monotonicity and `q >= Q` resp. `q >= sqrt Q`; with
`eps(q) = (2/3)C loglog q/log q + c (log q)^{-eps0} + c'/log q`, which
is decreasing for large `q`, the same proof gives
`2/3 - O(loglog Q/log Q + (log Q)^{-eps0})`, the `sqrt Q` split costing a
factor at most `2` in the first term.

## 3. The Montgomery--Taylor variant (Appendix D)

Every object of D.1-D.4 is stated for `lambda in (0, 1]` with constants
independent of `lambda`: `theta = lambda/sqrt2 <= 1/sqrt2` (3221-3233),
`M_0`, `A = 5 sqrt2 lambda/(4L) <= 1.767767/L` (3315-3320),
`kappa_MT <= 1.05` for `lambda <= 1, L >= 6` (3337-3339, 3374-3378),
`C_rho^MT <= 2.7e4` (3394-3399), `a >= 0.5068` for `lambda <= 1, L >= 6`
(3596-3600), `b -> (1/2)(1 + sin(sqrt2 lambda)/(sqrt2 lambda))` (3605-3611).
So items 2, 10, 15 transfer verbatim, as D.6 (3519-3570) says. The
functional `m*(lambda) = (cot theta + theta)/sqrt2` is explicit, with
`d m*/d lambda = -(1/2) cot^2 theta` (3445), so
`H*(1) - H*(1 - delta) = (H*)'(1) delta + O(delta^2) = 0.684755 delta + O(delta^2)`.
The ramp correction `m_lambda(phi_MT^2) = m*(lambda) + c(lambda)/L + O(L^{-2})`
is given at `lambda = 1` (`0.704570`) and `0.9` (`0.847935`) only
(3455-3458); it is `O(1/L)` uniformly for `lambda <= 1` because the
ramp integrand is bounded (`cos >= 0.76`) on two intervals of width 1,
but the text does not state the uniformity. UNCERTAIN only as to the
constant, not the order. Condition A7 and A8 move as in D.7
(3618-3660) and improve with the new `lambda` for the same reason as
in item 16.

Hence Theorem 1.1-MT (3470-3497) holds with
`0.6725007... - 0.684755 C loglog q/log q - (27/32)(1+eps0/4)^2 (log q)^{-eps0}(1+o(1)) - O(1/log q)`
and `0.8362503... - 0.3423775 C loglog q/log q - ...` for distinct
zeros, `C >= 2 + eps0`. The claim in J1 that the companion's error
list gives the same rate for Hua--Yang's constant is not checked here
(task (b) of PLAN.md).

## 4. The local changes required (the list for conclusion (ii))

1. Line 215: `lambda(q) := 1 - C loglog q/log q`, `C >= 2 + eps0` fixed;
   line 126 and the abstract/Theorem 1.1 rate (318-327, 91-99).
2. Lines 366-411 (error display): replace `2/3 - H(lambda(q)) = (2/3)/loglog q + ...`
   by `(2/3) C loglog q/log q + O((loglog q/log q)^2)`; delete
   "The buffer term lies below (2/3)/loglog q throughout" (399-400)
   and the dependent sentences; re-rank the three terms by `eps0`.
3. Lines 1539-1541, 1617-1618, 1655 (Prop 6.1(g)), 3802, 3819-3820:
   the Taylor expansion at the new `delta`.
4. Lines 1558-1565, 1650, 3001-3009: "faster than every power of
   log q" becomes `(log q)^{-C(1+o(1))}`, with `O_1/M << (log q)^{-C-3-eps0}`.
5. Lines 2537-2539 (Lemma F Step 4 remark): either add `C > 4 + eps0`
   as the hypothesis of that *remark* or replace "o(1)" by
   `O((log q)^{4+eps0-C})`; nothing downstream changes.
6. Lines 2597-2611 (B.4), 1383-1386, 3699-3700 (A5): the sufficient
   condition `log q > (2+eps0)(loglog q)^2` is replaced by
   `C >= 2 + eps0`, which gives `q/(2X) >= pi (1+o(1))`.
7. Lines 1063-1069 (Cor 4.5(ii)): `lambda >= 8/9` iff
   `log q/loglog q >= 9C`; threshold only.
8. Lines 1593-1594 (Prop 6.1 hypothesis), 3471 (Theorem 1.1-MT
   hypothesis), 3486-3489 (MT error terms: coefficient of
   `C loglog q/log q` is `(H*)'(1)`).
9. Lines 3691 (A2), 3712-3722 (A7, A8), 3731-3781 (roots),
   3795-3821 ("accessible q"): recompute the nominal thresholds;
   A5 no longer has a root; A7 remains binding, slightly lower.
10. Lines 3863-3866 (uniformity in T): A5 becomes `C >= A`.
11. Lines 441-446, 457-471 (Cor 1.2 proof): `eps_q` of the new form.
12. Line 1579-1588 (import convention): the last two sentences
    survive; the explicit `1 - 1/loglog q` is replaced.
13. Consistency: review-package.tex mirrors thmE (checker rule 1e);
    the Lean `H`-estimates (A.5) that encode `1 - 1/loglog q`, if any,
    need the same substitution (not checked here).

Everything else is read through `X`, `L`, `D_0`, `H` and survives
unchanged. The improvement is a factor `log q/((loglog q)^2)` for
`eps0 >= 1` and `(log q)^{eps0} loglog q` for `eps0 < 1` (J1's "factor
`log q/(loglog q)^2`" is the `eps0 >= 1` case).

## 5. Where J1 is wrong or overstated

- "B.4, B.7 and Lemma F Step 4 need X/q to beat (log q)^{4+eps0}":
  B.4 is A5 (`C >= 2+eps0`); B.7 needs `X/(qT) -> 0`, automatic for
  `C > 0`; Lemma F Step 4's `o(1)` is a remark that no bound consumes.
  The right constraint is `C >= 2 + eps0`, and the leading coefficient
  is `(2/3)(2+eps0)`, not `(2/3)(4+eps0)`.
- "Corollary 4.5 needs lambda >= 8/9": a threshold for a rounded
  display, not a constraint.
- "nothing else sees lambda": the taper reconciliation (item 5), the
  `lambda^2` in `D_0` (items 2, 12), the uniformity-in-T observation
  (item 17), Theorem 1.1-MT's hypothesis (3471), A2, A7, A8 and the
  "accessible q" paragraph all see it; none obstructs, all need
  editing.
- "2/3 - O(loglog q/log q + (log q)^{-eps0})": correct as a rate, and
  it is the best this text gives; the `(log q)^{-eps0}` is the buffer
  `6D_0/T`, which the text cannot remove without changing `D_0`.
