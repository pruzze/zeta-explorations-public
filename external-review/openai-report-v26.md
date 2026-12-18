# Referee report

**The new bandwidth and the stated rate survive this audit.** In particular, equality in C >= 2 + eps_0 is allowed. I found no consumer that still requires X/q -> 0; the revised proof uses quantities that remain small when X/q -> 1/(2π).

**I would nevertheless request revision.** The most substantial problems are the purported universal 0,6819 ceiling, the description of Part II’s hypotheses and proof status, and several incorrect explanatory statements. There are also repairable numerical and normalization errors. Remark 3.6’s identification with Connes is essentially correct.

Page numbers below refer to the supplied **Version 2.6-draft**. I checked the changed passages against their surrounding arguments, using the supplied diff to identify changes. Numerical recomputations described below are independent numerical checks, **not replacements for the missing Arb certificates**.

## A. The bandwidth, admissibility and explicit rate

### What checks out

Put x = log q and a_0 = 2 + eps_0. Then

\[
l=x+a_0\log x-\log(2\pi),\qquad
\lambda=1-\frac{C\log x}{x}.
\]

The identity in Appendix B.4, p. 35, is correct:

\[
\log\frac{q}{2X}
=(C-a_0)\log x+\log\pi
+\frac{C\log x}{x}\bigl(a_0\log x-\log(2\pi)\bigr).
\]

Consequently:

- If C > a_0, then q/(2X) -> infinity.
- If C = a_0, then q/(2X) -> π, so X/q -> 1/(2π).
- If C < a_0, then q/(2X) -> 0, and A5 eventually fails.

Thus **C >= 2 + eps_0 is exactly the condition needed for eventual A5 within this fixed-C bandwidth choice and at the exact height specified in Theorem 1.1**. This is a statement about the proof as organized around A5, not a universal optimality claim about every possible argument.

The following checks cover the consequential consumers of lambda.

| Condition or consumer | Audit result |
|---|---|
| A1–A4, p. 49 | Eventually satisfied: q >= 5, lambda > 0, L >= 4 and d >= 1. For the MT variant, replace L >= 4 by L >= 6. |
| A5; Lemmas 4.3–4.4 and Lemma F | X < q/2 suffices for the stated congruence exclusions and the joint ± inverse-partner count. These arguments do not require X/q -> 0. Prime-power exclusions vanish because X < q. |
| A6 | D_0 = (3L/8)^2(1 + eps_0/4)^2. Its lower bound follows from L >= 4, while D_0/T = O(x^(-eps_0)) -> 0. |
| A7; pp. 13–16 | The exact tail factor is exp(−eps_0 lambda l/8). Once lambda >= 1/2, it beats every fixed negative power of log q, even after the polynomial prefactor. |
| A8 | Its left side tends to zero and H(lambda) tends to 2/3. It is eventually satisfied. Its printed numerical interpretation remains nominal. |
| Averaged trace, Lemma 4.1 | The prime contribution uses sqrt(X)/q <= q^(-1/2)sqrt(T), which is q^(-1/2+o(1)). |
| B.7’s unrestricted corrections | O_1/Mbar << X/(qTl) = O(x^(-C-1)); O_2/Mbar << X/(qTl²) = O(x^(-C-2)). These remain negligible at the minimal C. |
| B.6’s end effects | Relative size O((log L)(log T)/T) = O((log log q)² x^(-2-eps_0)). |
| Taper and density reconciliation | a,b = 1 + O(1/L), J_T = 1/3 + O(1/L), and m(lambda_1) − m(lambda) = O(1/L). Here L is asymptotic to log q. |
| Corollary 1.2 | Nonnegative weighting preserves the rate. The sqrt(Q) split costs fixed factors in the two logarithmic errors and a negligible small-modulus contribution. |
| MT variant | Its normalization stays bounded away from zero, its window constants stay bounded, and H* is continuously differentiable at 1. The same rate follows. |

One potentially misleading threshold comparison is actually handled correctly: **lambda >= 8/9 need not hold at the eps_0 = 2 threshold in Table 2**. The text explicitly confines that requirement to the rounded q^(-eps_0/9) display; A7 and the assembly retain the exact exponential.

For t = C log log q/log q,

\[
\frac23-H(1-t)=\frac23t+t^2+O(t^3).
\]

Together with the buffer loss 6D_0/T, the preceding estimates give

\[
O\!\left(\frac{\log\log q}{\log q}+(\log q)^{-\varepsilon_0}\right).
\]

The distinct-zero calculation has the same order of error. Its explicit buffer charge is 3D_0/T, half the simple-zero charge. For eps_0 < 1, the buffer term cannot generally be dropped from the displayed rate.

The constant-factor qualification on p. 51 is also correct. At minimal C, replacing T by cT permits c <= π, including equality, but eventually violates A5 when c > π. Taking C > 2 + eps_0 accommodates every fixed c.

### Independent threshold recomputation

Using **6,56 × 10^8 as the nominal upper-bound substitute for C_rho²**, I obtain:

| eps_0 | log10 of A7 root | Rounded threshold | log10 of nominal A8 root |
|---:|---:|---:|---:|
| 0,5 | 313,01090634 | 10^314 | 8,97580450 |
| 1 | 147,50382037 | 10^148 | 9,19793612 |
| 2 | 70,51312605 | 10^71 | 13,21303125 |

For the MT calculation, multiplying that A7 constant by 1,1025 gives root exponents 313,75453952; 147,87732275; and 70,69948719. The same rounded thresholds therefore suffice.

I also checked the subsidiary thresholds for positive lambda, L >= 4, L >= 6, d >= 1, X >= 2, l >= 63, lambda >= 1/2 and lambda >= 8/9. Their printed upward roundings are consistent.

These calculations **do not make Table 2 an effective threshold for the theorem**. The text correctly acknowledges unspecified constants outside this nominal computation.

### Finding 1 — “Exact roots” and squaring q_0 use inconsistent precision

**Classification: imprecision.**

**Location:** p. 50, Table 2 and the following corollary paragraph.

**What is wrong:** The parenthesized roots are not exact. For example, 10^(313,01) is slightly below the nominal A7 root. Moreover, the displayed q_0(0,5) is 10^314, whose square is 10^628, whereas the corollary quotes 10^627. The latter is a valid upward rounding after squaring the **unrounded** root, but it is not the square of the displayed q_0.

**Source checked:** A7–A8 as printed in Table 1, Table 2, and the sqrt(Q) split in Corollary 1.2.

**Proposed replacement:**

> The parenthesized values are numerical approximations to the largest roots of the nominal conditions, with C_rho² replaced by its upper bound 6,56 × 10^8. The quoted integer exponents round those roots upward. Let r_0 denote the unrounded nominal root. The raw-count corollary requires Q > r_0²; rounding these squared roots upward gives 10^627, 10^296 and 10^142.

Alternatively, retain the literal requirement Q > q_0² and change the first displayed bound to 10^628.

## B. Certified values and numerical inputs

### Uses and directions

I found the following uses consistent with the definitions.

| Location and claimed enclosure | Actual use and direction |
|---|---|
| p. 5: enclosure of I_b | The **lower** endpoint gives upper bounds for expressions involving 1/I_b, including C_rho² and the ramp slope. The **upper** endpoint is appropriate in the positive I_b terms in D.3. |
| p. 15, Corollary 3.5: C_rho² <= 6,56 × 10^8 | Used as an upper tail constant and in nominal A7 calculations. This is the correct direction. |
| p. 27, Proposition 7.3(b): 0,02981 tau^(-2) | Explicitly declared unused. The required proof in B.3, Step 6, uses its separate analytic bound. I found no later substitution of 0,02981 into that proof. |
| p. 43, D.1(v): e^(-4)/I_b in [2,6054; 2,6055) | Its upper endpoint yields the upper derivative bounds 10,43 and 31,3, followed by the MT bounds 13,1 and 32,6. |
| p. 45, D.4: 1,05² C_rho² <= 7,24 × 10^8 | Used for the MT tail. It already follows from the preceding upper bound: 1,05² × 6,56 × 10^8 = 7,2324 × 10^8. |
| pp. 47–48, D.7: a(6,1) in [0,7636; 0,76363) | Monotonicity in L and lambda gives a >= 0,7636 in the stated region, hence 1/a <= 1/0,7636 < 1,31. The reciprocal direction is correct. |
| p. 47: a(2,3745;1) >= 1/2 | Correctly extended by the two monotonicities. This does not replace the variant’s actual L >= 6 requirement. |

Ordinary independent numerical evaluation gives

\[
I_b\approx0{,}00702985840660965624,
\qquad
C_\rho^2\approx655\,869\,104{,}0304,
\]

and a(6,1) approximately 0,7636274505, consistent with the stated enclosures.

The empirical Fourier-decay fit on p. 32 is not used in place of the proved Gevrey decay. Nor are the numerical taper coefficients needed to establish the theorem’s O(1/L) taper error.

**Verification limit:** without the certificates and scripts, I cannot authenticate the Arb claims, particularly the enclosure over the unbounded region |tau| >= 1. Agreement from quadrature is not certification. This is a limit of the supplied review material, not evidence that the enclosures are false.

There are, however, two numerical-presentation defects.

### Finding 2 — A rounded-down quantity is asserted to be an upper bound

**Classification: error, with a harmless repair.**

**Location:** p. 44, D.3(a): “A/9 <= 0.0327364”.

**What is wrong:** At lambda = 1 and L = 6,

\[
A/9=\frac{5\sqrt2}{216}
=0{,}0327364250549\ldots
>0{,}0327364.
\]

**Source checked:** D.2’s exact definition of A and D.3’s geometric-series estimate.

**Proposed replacement:**

> A/9 <= 5 sqrt(2)/216 < 0,03273643.

Using the exact expression, the subsequent bounds remain safe: the corresponding ramp factor is approximately 1,0415354560 and the total factor approximately 1,0487213024, below the printed upper bounds 1,041536 and 1,048722. Thus kappa_MT <= 1,05 survives.

### Finding 3 — Rounded coefficients cannot be exact coefficients of O(L^-2) expansions

**Classification: imprecision; a small proof gap for the stronger remainder statement.**

**Location:** pp. 45–46, D.5, the expansions containing 0,704570/L, 0,847935/L and 0,6429136/L.

**What is wrong:** A rounded decimal cannot literally replace an exact first-order coefficient in an equality with an O(L^-2) remainder: the rounding difference contributes a nonzero constant times 1/L.

Also, the added support-size argument establishes a uniform **O(1/L) perturbation**. By itself it does not calculate the coefficient or establish the displayed uniform O(L^-2) remainder.

**Source checked:** The functional m_lambda in D.5 and a boundary expansion of the manuscript’s own ramp.

For the MT profile, the exact coefficient is

\[
K_{\rm MT}(\lambda)
=\lambda\cot^2(\lambda/\sqrt2)
 \int_0^1(1-\rho_B(y)^2)^2\,dy.
\]

It gives

\[
K_{\rm MT}(1)\approx0{,}7045697984,\qquad
K_{\rm MT}(0{,}9)\approx0{,}8479355284.
\]

The flat-profile coefficient at lambda = 1 is approximately 0,6429135501.

**Proposed replacement:**

> Uniformly for lambda in [1/2,1],  
> m_lambda(v_L) = m*(lambda) + K_MT(lambda)/L + O(L^-2),  
> where K_MT is the integral expression above. In particular K_MT(1) ≈ 0,704570 and K_MT(0,9) ≈ 0,847936.

Add a short boundary-coordinate Taylor expansion if retaining the O(L^-2) claim. Alternatively, state only the uniform O(1/L) estimate needed by the theorem. No uncertified decimal coefficient is necessary for the new rate.

## C. Remark 3.6 and Connes

I checked Connes’s **Section III, Theorem 1 and Corollary 2**, and the distinction drawn in Section VIII.

The substantive identification is correct:

- delta > 1 is the right hypothesis.
- The multiplicity is min(m_rho,n_delta), with n_delta the largest integer **strictly less** than (1 + delta)/2.
- Consequently, 1 < delta <= 3 counts each distinct critical zero once, including at delta = 3. It does not select only simple zeros.
- The PDF correctly contains the conjugate of chi-tilde in eta_F and complex conjugation in the sharp involution; these overlines can disappear in text extraction.
- With normalized compact Haar measure, the stated change of variables gives F-hat(gamma). The resulting matrix is the multiplicity-erased critical-line part of G_chi.

The remark does not identify the entire indefinite Weil form with this spectral trace, and its warning about Connes’s formal trace calculation is justified. [arxiv.org](https://arxiv.org/pdf/math/9811068?utm_source=chatgpt.com)

### Finding 4 — Specify the measure and preserve the tail errors

**Classification: imprecision.**

**Location:** p. 16, Remark 3.6.

**Source checked:** Connes, III.1–2; the manuscript’s Section 5.

**Proposed replacements:**

> Use d*g = dκ dt/t, with integral dκ over Zhat^× equal to 1.

And replace “which after the tail passage … are those of the full form” by:

> which Section 5 replaces by the corresponding quantities of the full form, up to the stated tail errors.

These are precision edits; the claimed identification needs no substantive reversal.

## D/F. Errors and gaps in the changed material and related arguments

### Finding 5 — The 0,6819 ceiling is not established for “all bandwidth-one certificates”

**Classification: error — unsupported generalization.**

**Location:** p. 46, “where these numbers sit”, including the ensuing discussion of the remaining 0,0094.

**What is wrong:** The proof-level statement in the cited source restricts the certificate class and gives a stability bound of the form

\[
p_0+2{,}55\cdot10^{-6}
\left(|r'(1)|+\int_0^1|r''(u)|\,du\right),
\qquad p_0\le0{,}6818287.
\]

The sub-0,6819 conclusion requires the stated derivative restriction, or the specified windows, together with the validity and enclosure hypotheses. It is not a uniform bound over arbitrary bandwidth-one certificates. [arxiv.org](https://arxiv.org/html/2608.13637v2?utm_source=chatgpt.com)

**Source checked:** Alpöge–Furman, §7.2, including the displayed hypotheses `hvalid` and `EnclOK`.

**Proposed replacement:**

> For the restricted first- and second-trace certificate class and the regularity and enclosure conditions in [1, §7.2], that source obtains a bound below 0,6819. No universal ceiling for all bandwidth-one arguments is claimed here.

Delete or similarly qualify the numerical “gap remaining” interpretation. The external enclosure hypothesis must not be silently replaced by the manuscript’s unrelated Arb certificates.

### Finding 6 — The statement about unavailable higher moments is too broad

**Classification: error — unsupported scope claim, also outdated.**

**Location:** p. 46: “the higher moments are unavailable unconditionally in this range”.

**What is wrong:** The cited discussion concerns a particular diagonal method for trace powers. It does not establish universal unavailability of higher or mixed moments. Xu’s new zeta work also makes that broad formulation untenable; its higher and mixed moments must, however, not be transferred without proof to this family. [arxiv.org](https://arxiv.org/html/2608.13637v2?utm_source=chatgpt.com)

**Source checked:** [1], §7.2(e) and §7.3; Xu’s statement and moment construction.

**Proposed replacement:**

> The present proof supplies first and second trace estimates for this growing-conductor family. It does not supply the additional higher or mixed moment estimates needed to improve the bound by those methods.

The currency addition concerning Xu is given below.

### Finding 7 — The full principal-character correction does have a sign

**Classification: error.**

**Location:** p. 39, B.7: “Against Phi(tau − tau')² over I × I it has no sign”.

**What is wrong:** The immediately preceding object is the **full** correction −M[P_0,P_0]/(q − 2). Put g = phi² * phi². Since g >= 0 and Phi² = g-hat,

\[
M[P_0,P_0]
=\int_{\mathbb R}g(u)
 \left|\int_I P_0(t)e^{-itu}\,dt\right|^2\,du
\ge0.
\]

Thus the full correction is nonpositive. After merging its diagonal into the exact diagonal coefficient, the residual O_1 + O_2 need not have a sign.

**Source checked:** B.7’s definitions and the manuscript’s Fourier-transform identities.

**Proposed replacement:**

> The full principal-character correction is nonpositive. After its diagonal part has been merged into the exact diagonal coefficient, the residual O_1 + O_2 need not have a sign; those residual terms are bounded in absolute value below.

The subsequent absolute-value estimates remain usable.

### Finding 8 — The main-term comparison points in a circle

**Classification: gap, readily repairable.**

**Location:** p. 38, B.6, and p. 40, B.7, “Comparison with the main term”.

**What is wrong:** B.6 refers to B.7 for the lower bound on Mbar and the absence of prime-part cancellation. B.7 asserts the comparison and cites B.6.

**Source checked:** The two passages and the preceding absolute estimates.

**Proposed replacement:** Insert the missing positivity argument. The same Fourier identity gives M[P_X,chi,P_X,chi] >= 0. The archimedean contribution is asymptotic to

\[
\frac{b}{2\pi}LTl^2,
\]

and the averaged mixed term is O(l sqrt(X)/(q − 2)). This supplies the lower comparison; the diagonal and absolute off-diagonal estimates supply the upper comparison.

Alternatively, normalize the end-effect estimate directly by the explicit positive scale LTl². The absolute end-effect calculation itself does not depend on the circular citation.

### Finding 9 — A numerical comparison has lost its eps_0 specification

**Classification: error.**

**Location:** p. 19, Lemma 4.3: “less than 3.0·10^-3 at log q = 100 (3.1·10^-3 at eps_0 = 1), at C = 2 + eps_0”.

**What is wrong:** The first number is not uniform in eps_0. Direct evaluation of the displayed identity gives:

| eps_0 | m(lambda_1) − m(lambda), at log q = 100 |
|---:|---:|
| 0,5 | approximately 0,00294519 |
| 1 | approximately 0,00301510 |
| 2 | approximately 0,00316360 |

**Source checked:** Lemma 4.3’s exact identity and Proposition 7.3(c), which does specify eps_0 = 0,5.

**Proposed replacement:**

> … less than 3,0 × 10^-3 at log q = 100, eps_0 = 0,5 and C = 2,5; at eps_0 = 1 and C = 3 it is less than 3,1 × 10^-3.

The O(1/log q) reconciliation remains correct.

### Finding 10 — The theorem does not exclude every off-line zero

**Classification: error in explanatory prose.**

**Location:** p. 12, Lemma 3.2, Step 4, beginning “A single character with an off-line zero …”.

**What is wrong:** A family proportion lower bound does not exclude every individual off-line zero. Therefore “excluding that is the theorem’s conclusion” is false. The asserted necessary growth of the individual Frobenius norm is also not established by the surrounding argument.

**Source checked:** Theorem 1.1 and the actual averaged Cauchy–Schwarz step.

**Proposed replacement:**

> No uniform per-character bound of the required size is established here. We instead control the Frobenius norm after averaging over the family.

The subsequent argument does not need the disputed explanation.

### Finding 11 — Two MT normalization statements are literally inaccurate

**Classification: imprecision.**

**Locations:** p. 46, the unique-minimizer assertion; p. 48, D.7’s statement that the interval for b is “simply replaced by this value”.

**What is wrong:**

First, cos(sqrt(2) lambda s) does not have integral 1. On the unit-integral slice, the minimizer is its normalized version. Since the original functional is homogeneous of degree zero, it cannot have a unique minimizer over unrestricted nonzero L² functions.

Second, finite-L b is not equal to its limiting value. The ramp decreases it on intervals of positive measure.

**Source checked:** The definitions of m_lambda and b in D.5 and D.7.

**Proposed replacements:**

> On the slice integral psi = 1, the unique minimizer is psi_lambda*/integral psi_lambda*. Without normalization, the minimizing profile is unique up to nonzero scaling.

And:

\[
b=b_*(\lambda)+O(1/L),\qquad
b_*(\lambda)=\frac12\left(1+\frac{\sin(\sqrt2\lambda)}{\sqrt2\lambda}\right).
\]

> In particular 0 < b <= b*(lambda) <= 1, and b is bounded away from zero uniformly for L >= 6 and lambda in [1/2,1].

Neither correction changes the MT rate.

### Finding 12 — The additional Hua–Yang rate needs its own uniformity argument

**Classification: gap.**

**Location:** pp. 9–10, the claim that the companion paper’s estimates give the MT constant minus O(log log q/log q), after a uniformity check it does not perform.

**What is wrong:** The source takes fixed lambda first and then lets lambda approach the endpoint. Its stated constants may depend on fixed parameters. A quantitative moving-bandwidth conclusion requires an additional argument.

**Source checked:** Hua–Yang, arXiv:2609.27808, Theorem 2.2, Corollary 2.3 and the final limiting argument. [arxiv.org](https://arxiv.org/abs/2609.27808?utm_source=chatgpt.com)

**Proposed replacement:**

> The companion paper establishes the limiting Montgomery–Taylor constant. Obtaining the stated quantitative rate from its estimates requires an additional uniformity check as lambda approaches 1; that rate is not stated there.

Alternatively, include that check. The estimates appear compatible with it, but compatibility is not a proof.

This concerns the claimed rate **at the MT constant**. It does not undermine the observation that Hua–Yang’s stronger limiting constant implies the weaker numerical conclusion of Theorem 1.1 eventually.

### Finding 13 — Part II’s stated hypothesis and proof architecture are not aligned

**Classification: gap in the supplied text.**

**Location:** pp. 30–31, Theorem 10.2 and “therefore assumes P(lambda)-under-ZFS”.

**What is wrong:** The theorem states ZFS as its hypothesis, while the subsequent account identifies P(lambda) as the required prime-side input and points to repository modules for its discharge. The supplied article does not provide a complete proof of ZFS => P(lambda).

This distinction matters particularly after GRH: proving ZFS does not supply an omitted analytic implication.

**Source checked:** Sections 9–10 and the explicit statement on p. 31 that the Part I reduction is not transported to this range.

**Proposed replacement:**

> Assuming the prime-side hypothesis P(lambda), the imported zero-side argument gives the displayed conclusion. To state this as a theorem under ZFS alone, we use the following precisely stated and proved implication ZFS => P(lambda): …

Supply that implication in the article or give a stable, precise reference to a complete proof. I have not established that the repository module fails; I am identifying what the supplied text leaves unverified.

### Finding 14 — The conductor-range comparison needs a restriction on delta

**Classification: error.**

**Location:** p. 30: “weaker than GRH in three independent directions”, including “exponent lambda − 1 + delta, not all k <= Q”.

**What is wrong:** Only delta > 0 is assumed. When delta >= 2 − lambda, the permitted conductor range reaches or exceeds Q.

**Source checked:** Definition 10.1.

**Proposed replacement:**

> ZFS restricts the condition to a right-hand strip and finite height and conductor ranges. If 0 < delta < 2 − lambda, its conductor range is also smaller than k <= Q.

### Finding 15 — CLLR’s GRH conclusion already places the zeros on the line

**Classification: error.**

**Location:** p. 30: “The conclusion adds on the line to CLLR’s GRH-conditional simple.”

**What is wrong:** Under GRH, simple nontrivial Dirichlet zeros already lie on the critical line. This was incorrect even before the recent proof.

**Source checked:** The meaning of the GRH assumption in the cited comparison.

**Proposed replacement:**

> CLLR’s conclusion under Dirichlet GRH already concerns simple zeros on the critical line. The distinction proposed here concerns the proof through the strip input and the stated family and height formulation.

## E. Currency: affected sentences and replacements

I checked the current primary sources, including the actual TeX statements of the two new Zenodo papers. The following updates distinguish the truth of a theorem from the dependencies of a particular proof.

### Finding 16 — Part II’s zero-free-strip hypothesis is no longer an open assumption

**Classification: imprecision in current-status descriptions; error wherever openness is asserted.**

**Source checked:** Sutherland’s MIT verification page confirms the five displayed statements, including nonvanishing for every Dirichlet character when Re(s) > 1/2, apart from the trivial-character pole. For 1 < lambda < 2, this supplies Definition 10.1’s ZFS. I checked the reported statements and verification results; I did not rebuild the proof. [math.mit.edu](https://math.mit.edu/~drew/grh/?utm_source=chatgpt.com)

The affected passages are:

| Page and passage | Proposed replacement or amendment |
|---|---|
| p. 1, abstract: “A conditional counterpart … under a zero-free-strip hypothesis” | “Part II gives a modular zero-free-strip formulation. Dirichlet GRH now supplies the strip condition; the status of the required prime-side implication is specified in Section 10.” |
| p. 2: “Part II … states the conditional counterpart.” | “Part II states the corresponding zero-free-strip formulation.” Add the preceding status clarification. |
| p. 2: “A zero-free strip … yields the proportion …” | “The proposed deduction uses ZFS through P(lambda). ZFS is now supplied by Dirichlet GRH.” Resolve Finding 13 before asserting the deduction without qualification. |
| p. 27: “Part II is separately conditional, and its open items …” | “Part II has separate analytic inputs not covered by Propositions 7.1–7.3; its strip hypothesis is now known.” |
| p. 27: “Theorem 10.2 assumes ZFS …” | Retain as a description of a modular statement, adding “which now follows from Dirichlet GRH”. |
| pp. 27–28: “The prime-side hypothesis P(lambda) … remains open” | “The prime-side hypothesis P(lambda) is not established in the supplied argument.” Do not equate this proof-status issue with an open zero-free-strip conjecture. |
| p. 29: “an unconditional proof … would need zero-free-strip input …” | “This route uses the zero-free-strip input of Section 10, now supplied by Dirichlet GRH.” |
| p. 29: “The strip-conditional theorem … is the sharpest formulation obtained …” | “Section 10 records the modular formulation obtained by this argument; the status of its prime-side input is stated separately.” |
| p. 30: “Theorem 10.2 is conditional and concerns the weights W(q/Q)” | “Theorem 10.2 concerns the weights W(q/Q); its remaining proof qualification is the prime-side implication identified below.” |
| pp. 4 and 30: “The strip-conditional theorem” | “The zero-free-strip formulation”. |
| p. 30, “Assume ZFS …” and “If ZFS(2 − epsilon,delta,B) holds …” | These can remain as modular hypotheses, followed by: “Dirichlet GRH supplies these hypotheses for every fixed bandwidth below 2.” They do not resolve Finding 13. |
| p. 31: “P(lambda) that ZFS is invoked to discharge” | Identify the exact proved implication and its source; state that ZFS itself is now available. |

The correct update is not simply to replace every occurrence of “conditional” by “unconditional”.

### Finding 17 — Liu’s hypothesis status needs updating

**Classification: imprecision.**

**Location:** p. 10, the added Liu paragraph.

**Source checked:** Liu’s Theorem 2 and Corollaries 2 and 5, together with the now-established Dirichlet GRH. [hexagonmath.org](https://hexagonmath.org/pdf/2611.00509v1?utm_source=chatgpt.com)

Two sentences need attention:

| Passage | Proposed replacement |
|---|---|
| “… the ordinates gamma being complex in general.” | “The formalism permits complex ordinates without invoking GRH; the established Dirichlet GRH makes the actual ordinates real.” |
| “Its statements on simple zeros assume the generalized Riemann hypothesis …” | “Liu states the 2/3 conclusion under Dirichlet GRH, now established. His 11/12 conclusion additionally assumes the stated Hardy–Littlewood-type conjecture; that additional assumption remains.” |

The latter sentence is accurate as a historical report of Liu’s wording, but incomplete as a current account. The extra Hardy–Littlewood assumption must not be removed.

### Finding 18 — The prime-modulus literature comparison omits a directly stronger dyadic result

**Classification: imprecision — incomplete current positioning.**

**Locations:**

- p. 1, the abstract’s sentence beginning “Hua and Yang prove the stronger Montgomery–Taylor constant …”;
- p. 2, “Hua and Yang treat the same family …” and the ensuing comparison;
- pp. 9–10, Section 2’s account of the current prime-modulus results.

**Source checked:** [DOI 10.5281/zenodo.24903044](https://doi.org/10.5281/zenodo.24903044), version 3, Theorem 1.1; and [DOI 10.5281/zenodo.24908201](https://doi.org/10.5281/zenodo.24908201), Theorem 1.1 and Corollary 1.2.

The Hua–Yang statements remain true. Add a present-day update rather than rewriting the historical chronology.

**Proposed addition:**

> The author’s later paper [24903044] proves at least 0,679235 − O(E) simple zeros and 0,839617 − O(E) distinct zeros for the same prime-modulus family in both [-T,T] and (T,2T], where E = log(qT) log T/T + 1/log(qT). Its proof uses Dirichlet GRH, now established. At the height considered here, E = O(1/log q).

That is a direct improvement of both limiting constants and the displayed error scale in the same dyadic setting.

Add separately:

> A second paper [24908201] obtains 19/27 − o(1) simple zeros in the symmetric interval [-T,T] throughout its stated polylogarithmic range. It does not state the dyadic conclusion considered here.

**Do not replace 2/3 by 19/27 in the present dyadic theorem on the strength of that cumulative statement.**

### Finding 19 — The conductor-averaged overview omits D’Souza’s unweighted results

**Classification: imprecision — incomplete current positioning.**

**Affected passages:**

| Location | Sentence or comparison needing an accompanying update |
|---|---|
| p. 1, abstract | The closing literature comparison mentions only Johns’s weighted family. |
| p. 2 | “Averaged over all conductors … 56%–60.44% …; for weighted conductor ranges … more”. |
| p. 2, final sentence | “Johns … has since proved unconditional bounds in a weighted conductor-averaged family”. |
| p. 8, Remark 1.3 | The comparison with the full-family 56%–60,44% results. |
| pp. 9–10 | The conductor-family literature discussion. |
| pp. 29–30 | The outlook’s current comparison ends with Johns. |

**Source checked:** D’Souza’s release v1.0, README and family-paper statements. [Oliverds321/simple-zeros · GitHub](https://github.com/Oliverds321/simple-zeros?utm_source=chatgpt.com)

**Proposed addition:**

> D’Souza’s release v1.0 treats the unweighted family of all primitive characters of conductor 1 < q <= Q at T = (log Q)^(r + epsilon), r >= 3, and gives 0,7235 − O(log log Q/log Q) and 0,9059137927 − O((log Q)^(-theta)), for 0 < theta < 503/1994. The latter imports published zero-density estimates; its Lean statement retains those estimates as hypotheses. These full-family results do not imply a result for one prime modulus.

This does not cover the whole eps_0 > 0 height range of the present theorem, and it does not establish the same conclusion for arbitrary dyadic conductor weights. The quoted older results remain valid historical benchmarks.

### Finding 20 — Xu belongs in the updated moment and family comparisons

**Classification: imprecision through omission; the false higher-moment sentence is Finding 6.**

**Locations:** p. 46’s discussion of methods and constants; Section 2’s broader literature comparison if intended to be current.

**Source checked:** Xu, arXiv:2611.34546v2, Theorems 1–2 and Proposition 3. [arxiv.org](https://arxiv.org/html/2611.34546v2?utm_source=chatgpt.com)

**Proposed addition:**

> Xu obtains a simple-zero proportion 0,7127406684 for zeta using higher and mixed moments, under RH as stated; that hypothesis is now established. This is a zeta result and gives no asserted transfer to the present fixed-prime family.

For the conductor-family overview, also note:

> Xu’s Proposition 3 gives 0,93508798998 simple and 0,96754399499 distinct zeros in the specified CLLR weighted setting, under Dirichlet GRH, now established.

That setting uses its prescribed modulus and ordinate weights. It must not be presented as a sharper theorem for the current unweighted dyadic height window merely by comparing decimal constants.

### Statements that should remain

The new results do **not** make the following false:

- “No GRH enters this argument”, when describing this proof’s dependencies.
- The title or theorem’s phrase “on the critical line”.
- The optimum of the particular window-profile functional in Appendix D.
- The historical, dated descriptions of earlier results.
- P. 50’s identification of 0,6044 as the value in Sono’s named theorem.

In particular, I would not manufacture a “best known” error where the manuscript merely names a benchmark.

## Correction-batch checks that did not produce adverse findings

To make clear which corrections I accepted after checking, rather than merely noticing:

| Changed passage | Result |
|---|---|
| p. 2, O(1) contribution explicitly assigned to the **family average** | Correct repair. |
| pp. 5 and 17, distinction between the even zeta formula and the noneven Dirichlet test | Mathematically appropriate. The frozen historical source locator remains a verification limitation below. |
| pp. 7–9, corollary weighting, rate and window alignment | Correct with the stated family and common-window qualifications. |
| p. 12, pullback decomposition cited at proof level | Appropriate; the regrouping and rank–trace algebra check out. |
| pp. 13–15, local zero-count notation and conductor-uniform local-density explanation | Correct; negative ordinates are handled through the conjugate character. |
| pp. 15–16, exact versus rounded tail exponent | Correct distinction, essential to the new thresholds. |
| p. 19, use of L >= 4 despite the source’s w <= L/8 convention | The three specified uses permit the weaker condition at w = 1. |
| pp. 20–24, scope at X comparable to q and normalized unrestricted corrections | Correct; no residual need for X/q -> 0 was found. |
| p. 27, modulus cancellation in the archimedean remainder | Correct. The unused certified bound is kept separate from the proof’s analytic bound. |
| p. 30, restoration of (1 + eps_0/4)² in the buffer comparison | Correct; the displayed constants bound the stated coefficient, not D_0/T. |
| p. 32, empirical Fourier-fit wording and limited Lean coverage | The revised wording separates experiments and formalized components from the analytic proof. |
| pp. 34–37, Hua–Yang companion references, including Lemmas 6.2–6.3 | The cited density and finite-sampling roles match the companion paper; the family normalization must be retained. |
| pp. 43–48, MT derivative, tail and normalization changes | Correct apart from the numerical and finite-L wording findings above. |
| pp. 49–51, recalculated thresholds and constant-factor height caveat | Substantively correct, subject to Finding 1 and the explicit nominal-constant convention. |

## Verdict

**The bandwidth change is mathematically consistent with the proof’s stated estimates, and the advertised rate follows from them. C >= 2 + eps_0 is the right endpoint condition for this exact setup. Remark 3.6 is substantially correct. The claimed certified enclosures have the right directions and uses, but their certification remains unverified without the supplied certificate package.**

I would request **major revision of the claims and presentation** before acceptance: remove the universal-ceiling overclaim, align Part II’s theorem with its actual proved inputs, repair the sign and normalization statements, and update the literature with the correct family and height restrictions. None of the defects I found establishes a failure of Part I caused by the new bandwidth.

### What I did not check

- The missing Arb scripts, logs and interval certificates, especially the global |tau| >= 1 enclosure.
- A rebuild of the manuscript’s Lean project, the RH/Dirichlet-GRH development, or the independent proof checkers.
- A complete proof-level audit of the repository modules used for Part II.
- The proofs of the newly public D’Souza, Zenodo and Xu results beyond checking their statements, hypotheses and scope.
- The frozen original version of source [2]; the currently accessible replacement does not authenticate all historical equation numbers.
- Every book theorem-number citation or an independent rederivation of every unchanged imported analytic theorem.
- A reconstruction of Version 2.5.1 beyond the changes and context supplied by the PDF and diff.