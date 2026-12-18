# Review of Version 2.5.1-draft

16 November 2026. Build identifier in the PDF: `@@BUILD@@`.

## Scope and result

I read the six supplied documents, including the complete source diff, the changed-statements inventory, the deposited PDF and the source preprint. Page references below are to the 50-page **2.5.1 PDF**, unless explicitly labelled otherwise. Printed and physical page numbers agree.

The new end-effect argument survives the checks below. I found no new mathematical obstruction to the asymptotic conclusion from these corrections. This is a review of the requested changes and regressions, **not a verification of the entire main theorem**.

Two corrections remain necessary in the changed text: the assertion of q-independence of b in Section 4, and the exact-looking rounded value of a in D.7. There are also surviving inaccuracies in unchanged text, listed separately at the end. The global numerical supremum in C3 remains NOT VERIFIED: I recomputed the value at the proposed maximizer and searched a finite interval, but did not prove global maximality.

“CORRECT” below refers to the specified assertion in its standing parameter regime. An item with correct mathematics but a false exact numerical equality is marked INCORRECT and the distinction is explained. Numerical computations are floating point unless explicitly described as interval computations. None of the quadrature results below is an interval certificate.

## Task A — R1–R6

### R1 — CORRECT

**Place:** Section 1, p. 5; Corollary 3.5, p. 14; D.4, p. 42; D.7, p. 46; Appendix E, p. 47.

The definition now uses the actual integral, so rho_B(1)=1 follows exactly. My independent quadrature gives

\[
 I_b\approx0.00702985840660965623924127053035395607615539947535725.
\]

Thus `7.0298584066… × 10^{-3}` is a valid truncation, not an incorrectly rounded finite definition. The replacements of the purported exact values of C_rho squared and its MT counterpart by upper bounds are numerically safe; see C2.

The broader problem of rounded decimals with equality signs has **not** disappeared: in the changed text D.7 still has a=0.7636. Other, unchanged examples are in the final list.

### R2 — INCORRECT

**Place:** Section 4, paragraph “Notation carried in from the source paper’s §5”, p. 18; D.7, pp. 45–46.

Deleting “L-independent” is correct, but the resulting sentence still says that b is “q- and chi-independent”. Under the article's chosen L=L(q), this is false if read as independence of q along the family of windows. Exactly, for the flat window at w=1,

\[
 b(L)=1-\frac{2}{L}\left(1-\int_0^1\rho_B(t)^4\,dt\right).
\]

The coefficient in parentheses is positive. Consequently b varies with L and hence with q. The correct distinction is: b is character-independent; its dependence on q is through the window parameters; the displayed bounds are uniform.

Suggested replacement: “It is independent of chi; its dependence on q is through L, and b=1+O(1/L).”

D.7's **limiting** formula for b at fixed lambda is a different assertion and does not reintroduce finite-L independence. At lambda=lambda(q), even the limiting profile functional has indirect q-dependence through lambda.

### R3 — CORRECT

**Place:** Section 6(R2), pp. 22–23; Lemma F(iv), p. 31; B.5–B.6, pp. 33–35.

The global statement now allows logarithmic growth in |tau|/T. The bounded estimate is restricted to a compact window, and the prime-part bound is correctly identified as tau-uniform. I found no surviving claim that the complete B-bar is O(l) uniformly on the entire real line. The surviving l>=60 on p. 31 concerns |tau|<=2T; it is not a stale version of the new |tau|<=4T threshold.

### R4 — CORRECT

**Place:** Proposition 5.1(f), p. 21; Section 6(R2), p. 22; Proposition 7.1, pp. 23–24; B.6, p. 35; Appendix E, p. 49.

The error ratio is now bounded above using |E_1|+|E_2|. I found no surviving two-sided asymptotic for that ratio, for the actual errors, or for the lattice-tail sum. The lower comparison Psi_0 asymp log L has also been removed from the relevant claims.

The display on p. 35 containing

\[
 |E_1|+|E_2|\ll A\asymp B
\]

is legitimate: the two-sided comparison concerns the explicit positive expressions A and B, not the errors. Similarly, saying that an *upper bound* is of a certain size does not establish a lower bound for the error. “They give an upper bound of order …” would be clearer than the p. 35 prose, but the inequality chain itself is correct.

### R5 — CORRECT

**Place:** Appendix E, pp. 46–48, especially p. 48.

The former assertion that the nominal threshold itself makes the zero-proportion statement non-vacuous has been removed. The new sentence explicitly denies certification of a positive lower bound there. The surviving occurrence of “non-vacuous” says that A8 is a *necessary* condition for such an explicit budget; it does not claim sufficiency.

The earlier sentence “The proportion it delivers at a given q …” remains stronger in tone than the surrounding reservations; see the separate list of unchanged text. It does not undo the new explicit disclaimer, but should be qualified.

### R6 — CORRECT

**Place:** Appendix D opening, p. 40; D.4, p. 42; MT theorem status, p. 44; D.6/Table 3, p. 45; D.7, pp. 45–46.

The changed text now distinguishes structural transfer from numerical identity. It carries the changed C_2 and C_rho constants, retains the finite-window normalizations a and b, and no longer claims cancellation of b in every ratio.

The surviving “unchanged” and “cancels” claims checked here have specific justifications: support is unchanged in A.4; total variation remains 2; a really cancels in the trace identity. “Window-free” is now restricted to Lemma F/B.1–B.5, whose object is the density with a hard prime cutoff and does not use the profile. It is no longer applied to B.6.

This verdict concerns the transfer correction. The numerical exactness issue in D.7 is recorded in B5/C4, and the unchanged A8 Taylor formulas are separately flagged below.

## Task B — new mathematics

### B1 — CORRECT

**Place:** B.6, p. 35; comparison: source Lemma 5.4, p. 16.

Here is an independent reconstruction of the argument, rather than an appeal to the source's conclusion. Full-grid Cauchy–Schwarz gives |K_d|<=aL^2, since truncating either sum of squares only decreases it. Therefore

\[
 K_d^2\le aL^2|K_d|
 \le L^2\sum_{0\le k<d}\psi(\tau-\tau_k)\psi(\tau'-\tau_k),
\]

using a<=1. The complement of I×I is covered by the two regions in which at least one coordinate is outside I. Symmetry and |W|<=B-bar(tau)B-bar(tau') give exactly the product bound printed on p. 35. Covering the intersection twice is harmless.

Let F_k be the first integral in that product and G the second. On |tau'-tau_k|<=2T, |tau'|<=4T, so F_k contributes at most l Psi_0. On r>2T, |tau'|<=2r and

\[
 2C_2\int_{2T}^\infty
       (l/2+\log(r/T))r^{-2}\,dr
 =\frac{C_2}{T}(l/2+\log2+1).
\]

Consequently F_k=O(l Psi_0+C_2 l/T), uniformly over the finite lattice.

For the other factor, monotonicity and spacing h=2pi/L give

\[
 \sigma(\tau)\le\psi(\Delta)+\frac L{2\pi}
      \min(\Psi_0,C_2/\Delta),\qquad
 \sigma(\tau)\le dC_2\Delta^{-2}.
\]

The second inequality is for Delta>0. The endpoint Delta=0 is handled by the first inequality and has measure zero in any case. Both sides of I supply one Delta-integral. On Delta<=2T, the bound B-bar<=l/2 therefore yields

\[
 G_{\rm near}\le l\left[\Psi_0+
 \frac{LC_2}{2\pi}\left(1+
       \log^+\frac{2T\Psi_0}{C_2}\right)\right].
\]

This remains a valid upper bound if the crossover C_2/Psi_0 lies beyond 2T. On Delta>2T the other bound gives

\[
 G_{\rm far}\le \frac{dC_2}{T}(l/2+\log2+1)=O(C_2Ll),
\]

because d<=LT/(2pi). Multiplication gives the claimed

\[
 |E_2|\ll C_2L^3l^2\Psi_0
       (\log T+\log\Psi_0+O(1)).
\]

The elementary minimum branches give Psi_0=O(log L). Its lower bound 2 comes from integrating the constant branch up to r=2/||phi||_1: the other branches exceed it on that interval for the stated window constants and L>=4 (L>=6 for MT). Thus the uses of 2<=Psi_0 and Psi_0=O(L) are legitimate. Since T is the prescribed power of log q, log Psi_0 is absorbed by log T. The proof uses no global constant bound for B-bar and no lower comparison Psi_0 asymp log L.

### B2 — CORRECT

**Place:** Lemma F(iv), p. 31; B.6, p. 35.

On |tau|<=4T, the elementary logarithmic ceiling changes from log4 to log6. The numerical increment is

\[
 \frac{\log(3/2)}{2\pi}\approx0.0645318,
\]

so 1.34 plus that increment is below 1.41. Squaring is justified by nonnegativity and by

\[
 0.4775l+1.41\le l/2
 \quad\Longleftrightarrow\quad l\ge188/3.
\]

Hence l>=63 suffices.

For |tau|>4T, reapply the actual M(tau) bound in Lemma F(iv); do not infer a pointwise bound merely from the already-bounded supremum. The needed inequality is

\[
 2+|\tau|\le(2+4T)\frac{|\tau|}{4T}.
\]

The prime contribution is independent of tau, so the same derivation gives

\[
 \bar B(\tau)\le0.4775l+1.41+
       \frac1{2\pi}\log\frac{|\tau|}{4T}
 \le l/2+\log^+\frac{|\tau|}{4T}.
\]

These decimal bounds apply in the article's large-q regime. One can check the small principal-character correction directly: for q>=10^4,

\[
 \frac1{2\pi}+\frac{\sqrt{1+1/(q-2)}}\pi<0.4775,
\]

and sqrt(L(L+2))<=L+1 gives an additive constant below 1.41 with log6. All tabulated thresholds are vastly inside this regime. I do not interpret the decimal affine estimate as an additional theorem for every q>=5 with arbitrary unrelated l and L.

### B3 — CORRECT

**Place:** B.3, Step 6, p. 33; Lemma F(iv), p. 31.

For Re z=alpha>0, the stated Binet formula applies. Writing z=alpha+i tau/2 gives |Im z^2|=alpha|tau|. Thus the integral remainder is bounded by 1/(12alpha|tau|). Also

\[
 \log|z|-\log(|\tau|/2)
 =\tfrac12\log(1+4\alpha^2/\tau^2)
 \le2\alpha^2/\tau^2,
 \qquad |1/(2z)|\le1/|\tau|.
\]

At |tau|>=1 the maximum of the printed upper bound over the two permitted alpha values is attained at alpha=3/4, |tau|=1 and equals

\[
 \frac98+1+\frac19=\frac{161}{72}
 =2.236111\ldots<2.24.
\]

Dividing by 2pi gives approximately 0.3558881366<0.36. The +5 inside the numerator of the Lemma F M-bound has ample room for this: 2pi·0.36<5. For |tau|<=1 the lower value psi(1/4)>-4.23 and the bound at |tau|=1, together with monotonicity in |tau|, give a compatible bounded range. The change from the old tau^{-2} claim to 0.36 does not invalidate the displayed constants of F(iv).

### B4 — CORRECT

**Place:** Proposition 7.3(b) and proof, p. 25.

The conductor cancels exactly. From the digamma expansion, the coefficient of tau^{-2} in Re psi(alpha+i tau/2)-log(|tau|/2) is

\[
 2\alpha^2-2\alpha+\frac13=-\frac1{24}
 \quad(\alpha=1/4,3/4).
\]

Multiplication by 1/(2pi) gives -1/(48pi). Continuity on each finite compact subinterval of |tau|>=1, together with this finite limit after multiplication by tau^2, proves boundedness on the whole domain. Taking the maximum over the two parities is still absolute and q-independent. This proves the stated O(tau^{-2}), without using the numerical claim in C3.

### B5 — INCORRECT as printed; the new analytic bound is correct

**Place:** D.7, p. 45, continuing p. 46.

The integral formula for a is correct. At fixed s, rho_B(L(1/2-|s|)) is nondecreasing in L; at fixed s the cosine is nonincreasing in lambda on the stated range. Both factors are nonnegative. Integration proves the two monotonicity claims.

The core of length L-2 gives the rigorous bound

\[
 a\ge(1-2/L)\cos(1/\sqrt2)
 \ge\tfrac23\cos(1/\sqrt2)
 =0.5068297313\ldots>0.5068>1/2.
\]

Hence 1/a<=2 for L>=6, lambda<=1. No numerical quadrature is needed for that conclusion.

The error in the passage is the finite exact equality a=0.7636; my value is approximately 0.763627450501066. Replace the equality by an approximation sign. The use of a>=0.7636 as a numerical lower bound in D.7 is consistent with this computation, although the computation is not certified interval quadrature.

### B6 — CORRECT

**Place:** proof of Proposition 5.1, p. 22; comparison: source Proposition 5.5 and the D paragraph of Proposition 5.6, p. 17.

The source proof supplies the two stated errors on the reduced integral scale. Dividing separately by the averaged main term gives

\[
 \frac{l^2\log L}{bLTl^2}
 =O\!\left(\frac{\log L}{LT}\right),
 \qquad
 \frac{L^2\log L}{bLTl^2}
 =O\!\left(\frac L{l^2}\frac{\log L}{T}\right)
 =O\!\left(\frac{\log L}{LT}\right),
\]

because b is bounded below and L<=l. The second equality is an upper bound, using L^2<=l^2, not an assertion of equal leading errors. Along lambda(q)->1 both estimates have uniform constants. For MT, positivity of the limiting b and compactness of the relevant parameter range supply the analogous lower bound.

The factor 1+O(ell_1,chi^{-2}) becomes 1+O(l^{-2}), since ell_1,chi=l+2log2-1. There is no missing L^2 normalization in the new relative-error calculation.

### B7 — CORRECT

**Place:** Proposition 5.1(e), p. 21; Section 5, p. 20; Corollary 3.5, pp. 14–15.

Corollary 3.5 proves precisely a bound with a constant allowed to depend on fixed K and epsilon_0, after lambda=lambda(q) is chosen. Its exponential saving beats every fixed power of log q. It does not supply a single constant or a single onset uniform over unbounded K.

In the subsequent applications the tail is multiplied by fixed polynomial expressions such as sqrt(Tl), or divided by avg N. For each fixed epsilon_0 these require only one sufficiently large fixed K. No checked application chooses K=K(q), or requires the constant-free inequality theta_0<=(log q)^{-K} simultaneously for all K at the nominal q_0.

### B8 — CORRECT for the enumerated nominal conditions

**Place:** D.6/Table 3, p. 45; D.7, p. 46; A1–A8, p. 47.

Independently,

\[
 2\log(32.6/31.3)\approx0.0813883816531<0.09.
\]

This is the change in the **upper-bound expression** for Psi_0 when those two envelope ceilings are used, not an identity for the change in the actual integral of the minimum envelope.

C_2 is absent from the printed A1–A8. The sentence “C_2 enters no admissibility condition” is therefore correct if it refers to that enumerated nominal table. It must not be read as saying that a fully explicit end-effect smallness threshold is independent of C_2: such a threshold would of course depend on the end-effect constant, and A8 explicitly omits it.

For the displayed A8 congruence term, the worst inflation under the proposed replacement is bounded by

\[
 \frac{(1-2/L)^2}{0.7636^2}
 \le\frac1{0.7636^2}
 \approx1.71501593867<1.72.
\]

This checks the stated factor without assuming cancellation of a or b. The exact-looking Taylor formulas for the A8 right-hand budget are unchanged defects; see the final list.

## Task C — independent numerical recomputations

### C1 — CORRECT

**Place:** Section 1, p. 5.

Method: composite Simpson quadrature of the supplied bump integral, with Python Decimal arithmetic at 65 significant digits. I used 1 024, 2 048 and 4 096 panels. The respective results begin

```
0.007029858406609656239241270530353956048071...
0.007029858406609656239241270530353956076155...
0.007029858406609656239241270530353956076155...
```

The last two agree beyond the precision needed for the printed digits. Binary64 Simpson quadrature at 1 024 through 32 768 panels also agrees at its precision. The printed mantissa is a truncation: its next digit is 0, followed by 9.

**Status:** arbitrary-precision decimal floating point, supported by mesh refinement; **not interval-certified**. The long expansion records computed digits, not a proved enclosure or a proved error bound.

### C2 — CORRECT numerically

**Place:** Corollary 3.5, p. 14; D.4, p. 42; D.7, p. 46.

Substitution of the independently computed integral gives

\[
 C_\rho^2\approx655\,869\,104.030418,
 \qquad
 1.05^2C_\rho^2\approx723\,095\,687.193536.
\]

These are below 656 000 000 and 724 000 000 respectively. Even multiplication of the first printed ceiling by 1.1025 gives only 723 240 000. Therefore the two safety ceilings are mutually consistent. I used the supplied hypothesis kappa_MT<=1.05 here; this arithmetic check does not independently re-prove every derivative estimate in D.2–D.3 establishing that hypothesis.

Method: direct floating-point evaluation from C1, with binary64 exponential; about 15 significant working digits, values quoted to substantially fewer. **Not interval-certified**.

### C3 — NOT VERIFIED as a global supremum

**Place:** Proposition 7.3(b) proof, p. 25.

The conductor-free quantity evaluated was

\[
 F_\kappa(t)=\frac{t^2}{2\pi}
 \left|\Re\psi\left(\tfrac14+\tfrac\kappa2+\tfrac{it}{2}\right)
                  -\log(t/2)\right|,\qquad t\ge1.
\]

I computed digamma independently by recurrence to Re z>=100, followed by the Bernoulli asymptotic through B_20, in 65-digit Decimal arithmetic. At t=1 this gives

\[
 F_0(1)\approx0.0298048072018718795388636171994,
 \qquad F_1(1)\approx0.0133285619651553278094134059663.
\]

For a second computation I used recurrence to Re z>=20 in binary64 and a 20 001-point logarithmic grid on [1,1 000], separately for each parity. Both grid maxima occurred at 1, and the even-parity value was the larger. The large-t limit, independently derived in B4, is 1/(48pi)≈0.006631456.

Thus 0.02981 is a safe upward rounding of the value at the reported maximizer. It is **not** the exact supremum value, nor the usual nearest rounding of that value to five decimal places. The PDF's wording as a numerical upper bound is compatible with these computations.

However, a grid search and an asymptote do not exclude a larger unsampled maximum on the whole half-line. I have not supplied such an exclusion or an interval proof. **Precision:** roughly 15 significant decimal digits of working precision in the scan, 65 decimal working digits for the endpoint evaluation; no rigorous remainder enclosure for the latter. **Status:** floating point; global supremum NOT VERIFIED. This limitation does not affect the analytic O(tau^{-2}) proof, which does not use the numerical bound.

### C4 — INCORRECT as an exact equality; numerical threshold supported

**Place:** D.7, p. 45.

Method: write the integral as an elementary bulk integral plus a ramp integral,

\[
 a(L,1)=\sqrt2\sin\left(\sqrt2(1/2-1/L)\right)
 +\frac2L\int_0^1
   \cos\left(\sqrt2(1/2-t/L)\right)\rho_B(t)^2\,dt,
 \quad L\ge2.
\]

I used composite Simpson quadrature in binary64 for the inner ramp definition and the outer integral; doubling the outer panel count from 256 to 512 to 1 024 gave

```
a(6,1): 0.7636274505010636
        0.7636274505010660
        0.7636274505010662
```

Bisection in L then gave

\[
 L_{a=1/2}\approx2.37447454262343,
 \qquad a(2.3745,1)\approx0.500004903226064.
\]

Together with the analytically proved monotonicity in L and lambda, these computations support the numerical threshold for every L>=2.3745, 0<lambda<=1. The analytic L>=6 argument in B5 is independently sufficient for the proof.

**Precision:** binary64 working precision; mesh convergence supports the displayed approximately 12 significant digits. **Not interval-certified**. Change “a=0.7636” to “a≈0.7636”.

### C5 — CORRECT

**Place:** B.6, p. 35; Proposition 7.1, p. 23.

This calculation can be exact, with no floating-point issue. Treating the printed decimals as rational constants,

\[
 \frac{1.41}{0.5-0.4775}=\frac{188}{3}=62\tfrac23.
\]

Hence l>=63 is sufficient. Since the quantities squared are nonnegative, the squared inequality is equivalent to the unsquared one. **Method/precision:** exact rational arithmetic; no interval arithmetic needed.

## Task D — regression

### D1 — CORRECT: the reviewed corrections preserve the stated asymptotic result

**Place:** Theorem 1.1, p. 7; Corollary 1.2, pp. 7–8; Section 5, pp. 20–22; B.6, p. 35.

The complete supplied diff does not change either main statement. It does change proof inputs: the compact window grows to 4T, its sufficient l threshold becomes 63, the E_2 estimate uses l^2 rather than a compact-window supremum outside its domain, and a purported explicit digamma remainder is replaced by an analytic O(tau^{-2}) plus a separately proved coarse bound.

Those are genuine changes to the proof's accounting, but B1–B7 show that they retain the asymptotic errors used in the assembly. D2 checks the threshold regression. No changed numeric claim in D.7 is needed for the flat-profile Theorem 1.1 or Corollary 1.2.

This verdict is restricted to regression through the requested changes. It is not a fresh certification of all imported lemmas or of the complete theorem.

### D2 — CORRECT: no tabulated threshold has to move

**Place:** B.6, p. 35; Appendix E/A5–A7, p. 47; Table 2, p. 47; Corollary thresholds, p. 48.

At the rounded tabulated q thresholds, direct substitution in l=log q+(2+epsilon_0)log log q-log(2pi) gives approximately

| epsilon_0 | q threshold | l at that threshold |
|---|---:|---:|
| 0.5 | 10^362 | 848.51211824 |
| 1 | 10^170 | 407.51108139 |
| 2 | 10^78 | 198.52672527 |

All exceed 63, and l increases with q. The exact roots are also far above 63. No table exponent or corollary threshold changes because of this correction.

I also checked implication by the *conditions*, not just by the three rows. Here is a reproducible sufficient exclusion argument. Suppose l<=63 and put x=log log q, s=exp x. A2 gives x>1; l=s+(2+epsilon_0)x-log(2pi)>s, so x<log63<4.144. Write lambda=1-1/x. A5 gives

\[
 l<\frac{s-\log2}{\lambda},\qquad
 \epsilon_0=\frac{l-s+\log(2\pi)}x-2.
\]

I bounded epsilon_0 lambda l/8 on x in [1,4.144] using directed 50-digit Decimal interval endpoint arithmetic on 3 144 subintervals of width 0.001. For each cell [u,v], take

\[
 l_+=\min\left(63,\frac{e^v-0.693}{1-1/u}\right),
 \quad
 L_+=\min\left(l_+(1-1/v),e^v-0.693\right),
\]

with l_+=63 when u=1, and

\[
 \epsilon_+=\max\left(0,\frac{l_+-e^u+1.838}{u}-2\right).
\]

Every admissible point in that cell has epsilon_0 L/8<=epsilon_+ L_+/8. Outward-rounded exponentials and directed arithmetic give a maximum upper endpoint less than **15.382**, hence certainly less than 16. The constants use the strict inequalities log2>0.693 and log(2pi)<1.838. This is a finite interval certificate for this exclusion step, unlike the quadratures in Task C.

But I_b<=e^{-4} directly from the integrand, so C_rho^2>=4e^{17}. A3 gives L>=4, D_0>=9/4, and log(qT)>1. Thus A7's left side is greater than 4e^{17}e^{-16}>1, a contradiction. Therefore the stated A2, A3, A5 and A7 already force l>63. An explicit “l>=63” reminder would improve readability, but is not a new independent restriction.

### D3 — CORRECT: no needed lower-bound half found

**Place:** Section 6, pp. 22–23; Proposition 7.1, pp. 23–24; B.6, pp. 34–35; Appendix E, pp. 47–49.

The assembly needs the end effects to be small, the lattice tail to have an upper bound, and Psi_0=O(log L). It does not use a positive lower bound for the actual errors or for the lattice-tail sum. The E_2 simplification uses only a fixed positive lower bound for Psi_0, established by its constant branch; it does not need Psi_0>>log L.

There is a separate, necessary **main-term** lower bound for M-bar, referenced to B.7. That is not the discarded lower half of an error comparison. The reviewed replacements do not remove it or rely on it to manufacture a lower bound for an error.

### D4 — CORRECT as a structural transfer with D.5's profile substitution

**Place:** MT theorem status, p. 44; D.5, p. 43; D.6/Table 3, p. 45; Propositions 7.1–7.3, pp. 23–26.

For the three propositions individually:

| Proposition | What transfers | What must be evaluated for the product window |
|---|---|---|
| 7.1 | The envelope-integral proof, the powers of L,l,T, and the relative error order | C_2, the Gevrey-envelope C_rho, and a,b in the main-term normalization; no universal cancellation of b is available |
| 7.2 | The ratio/product frequencies, inner-integral bounds, and Plancherel-based per-pair upper bounds | b=L^{-1} integral phi^4; it remains a bounded factor, not the flat value |
| 7.3 | Coefficient coprimality, q-free digamma remainder, the diagonal integral's profile-generic derivation, and the O(1/L) density reconciliation | The diagonal/profile functional from D.5 and the actual a,b; the polynomial flat-profile identity must not be reused as the MT functional |

For 7.3 the property ||(phi^2)'||_1=2 survives exactly, so the O(L^2 log L) error retains its uniform form. The MT functional is smooth in lambda on a neighborhood of 1; replacing lambda by lambda_1 changes it by O(1/L), just as required.

The status clause explicitly excepts D.1–D.5 and D.7, so it permits this profile substitution. Under that reading its new wording is accurate. Reading “as stated” as retaining every flat-profile numerical identity would be inaccurate: D.5 is essential, not merely the replacement of C_2. I recommend explicitly saying “with the profile functional of D.5 and the window constants of D.6” to eliminate that ambiguity.

### D5 — CORRECT at the level actually claimed

**Place:** Section 6(R2), p. 22; Proposition 7.1, pp. 23–24; B.6, p. 35; Proposition 5.1(f), p. 21; Table 3, p. 45; Appendix E, pp. 47–49.

The six accounts agree:

| Place | Bound or role |
|---|---|
| Section 6 | E_1 uses B-bar_I squared, E_2 uses l squared; relative cost O((log L)(log T)/T) |
| Proposition 7.1 | Same separate bounds; compact window 4T; sufficient l>=63 |
| B.6 | Derives them with C_2 and Psi_0 explicit, then uses Psi_0=O(log L) |
| Proposition 5.1(f) | Combined bound O(C_2 L^3 l^2 log L log T) against L^2 M-bar |
| Table 3 | Structural combined estimate with l^2 Psi_0(1+log T), with MT constants substituted |
| Appendix E | A8 omits the end-effect constant explicitly; the later range discussion quotes an upper bound, not a two-sided asymptotic |

Replacing 1+log T by log T is legitimate at these thresholds. Suppressing C_2 in an asymptotic O-constant is consistent because the available flat and MT constants are absolute bounded numbers. Appendix E does not provide a complete numeric end-effect budget, and expressly says so; it is therefore not an independent numerical certification of the same estimate.

## Errors or qualifications in unchanged text

These are kept separate because they are outside the supplied changed passages. They are not structural proposals for a later edition.

1. **Rounded finite decimals still presented as exact equalities.** Examples include Section 1, p. 6, “m(0.9)=1.4111” (the exact value is 127/90); B.3 Step 6, p. 33, “1/2pi=0.15916” and “1/pi=0.31831”; D.1(v), p. 41, “I_b^{-1}e^{-4}=2.6054”; and D.7, p. 46, the truncated decimal formulas for H and H*. The first two reciprocal constants are particularly unsuitable as exact inequalities: 0.15916 is an upper rounding, whereas 0.31831 is a lower rounding. The later affine bounds can be justified using the exact constants, as in B2; their proofs should not rely on treating those two finite decimals as exact. Also Appendix E, p. 48, has `1.7276 × 10^29 = 10^29.238`, which is not an exact identity.

2. **A8's budget crossover is derived from first-order Taylor polynomials but described as exact.** D.7, p. 46, writes H(lambda(q)) and H*(lambda(q)) as constant minus slope/LL without remainder terms, then says the MT budget is larger “exactly when” LL>3.1005. Both functions have nonzero higher-order terms. Indeed the actual profile improvement is strict for every lambda>0: with theta=lambda/sqrt2,

   \[
   m(\lambda)-m^*(\lambda)
   =\frac1{\sqrt2}\left(\frac1\theta-\frac\theta3-\cot\theta\right)>0
   \quad(0<\theta\le1/\sqrt2).
   \]

   The last inequality follows, for example, from the convergent cotangent expansion on this interval, whose remaining coefficients in `1/theta - theta/3 - cot(theta)` are positive. Thus 3.1005 is a crossover of the two *linearized approximations*, not of the exact certificates. This does not challenge the asymptotic MT gain, but the asserted exact crossover is false.

3. **The A7 root-shift formula is a leading sensitivity estimate, not an exact displacement.** D.7, p. 46, gives Delta l=16log(kappa_MT)/(lambda epsilon_0). In solving A7, lambda, L, D_0 and log(qT) vary with q as well. They cannot all be frozen for an exact root displacement. The approximate language used for the following Delta log_10 q is appropriate; it should also qualify the Delta l formula. As a check, independently solving the printed nominal A7 equation gives log_10 q roots approximately (361.31976,169.44763,77.13600) with C_rho^2 set to 6.56e8, and (362.16817,169.87853,77.35325) when that ceiling is multiplied by 1.1025. These support the quoted rounded threshold exponents, while not making the sensitivity formula exact.

4. **The finite-q interpretation still has one overstrong phrase.** Appendix E, p. 48, retains “The proportion it delivers at a given q is H(lambda(q)) less the explicit errors of Section 1”. Since the same appendix says that the full constants and missing terms have not been discharged, this should identify a formal/profile budget rather than a certified finite-q delivered proportion. The new disclaimer in R5 is correct and should govern this sentence too.

## Review limits

I did not inspect or run the repository's numerical scripts or Lean development, and do not count the PDF's reports about those scripts as independent verification. I used the supplied PDFs and source diff, then my own calculations described above. I have not certified the global supremum in C3, nor interval-certified the bump or MT quadratures. No conclusion here relies on the numeric supremum. I have not repeated the prior report's proposals about title, main-theorem placement, contribution paragraphs, error-certificate presentation, or tables.
