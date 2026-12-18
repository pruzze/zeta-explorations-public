# ChatGPT 6 Pro report on paper 1 version 2 (verbatim)

Received 7 December 2026 in https://chatgpt.com/c/6b16c30a-42a8-83eb-a98f-6aea0163685b (worked 10 min 20 s), copied with the page's copy button. Memo: external-review/openai-review-prompt-paper1-v2.md. Text reviewed: external-review/paper1-v2-review/cgg-family-v2-draft.pdf (commit 668a5f7). Assessment: external-review/openai-critique-paper1-v2.md.

---

## Assessment

**I found no fatal error in the new bounded-height argument.** Taking the reviewed results of Sections 2–6 as the base, Section 7 proves Theorem 1.5 with the stated constant, counting convention, range, and uniformity. The argument in Remark 1.6 also gives the stated \(6/7-O((\log q)^{-1/2})\) proportion.

There are corrections and clarifications worth making. The most useful are an explicit justification of the prime-power contribution in Remark 1.6, a more precise account of the conductor weights in Remark 1.4(c), and two corrections to descriptions of earlier results. None changes either headline constant.

Page numbers below are the printed page numbers in the 39-page attachment. Source reviewed: cgg-family-v2-draft.pdf

## 1. Findings requiring correction or clarification

### 1. Page 33, opening of Section 7.6: the description of Lemma 5.2(d) is false

**Classification: error, confined to the exposition.**

**Passage:** “Theorem 5.6 is stated for every real \(t\) with \(|t|\le q\), including \(|t|<1\); Lemmas 5.7 and 5.2(d) are not.”

**What is wrong:** Lemma 5.2(d), on page 20, explicitly covers \(|t|\le1\), where it states
\[
\ell_\kappa(1/2+it)=L+O(1).
\]
The restriction \(|t|\ge1\) belongs to Lemma 5.7 and to the large-\(t\) part of Lemma 5.2(d).

**Source checked:** Lemmas 5.2(d), 5.7, and 7.12 in the manuscript.

**Proposed replacement:**

> Theorem 5.6 includes every real \(t\) with \(|t|\le q\). The normalization used in Lemma 5.7 requires \(|t|\ge1\); we replace it by a normalization using \(L\) in place of \(L_t\). Lemma 7.10 supplies explicit bounds for the archimedean factor throughout the real line.

The proof of Lemma 7.12 does not depend on the incorrect sentence.

### 2. Page 2, the GRH dependency statement has not been fully updated for version 2

**Classification: imprecision.**

**Passage:** “for the characters \(\chi\) modulo \(q\) (Lemma 6.4 only)”.

**What is wrong:** This describes the earlier argument, but not the whole revised paper. Theorem 7.17 also uses GRH to turn \(\widetilde W(\rho)\) into the nonnegative real quantity \(W(\gamma)\) for \(W_{\rm in}\) and \(W_{\rm out}\), making comparison with a sharp ordinate window possible. Remark 1.6 uses it for \(W_f(\chi)\ge m(\chi)\).

**Source checked:** Lemma 6.4, the first paragraph of the proof of Theorem 7.17, and Remark 1.6.

**Proposed replacement:**

> For the characters modulo \(q\), GRH is used in Lemma 6.4, in the positivity and sharp-window comparisons of Theorem 7.17, and in Remark 1.6.

Alternatively, qualify the existing dependency statement as applying specifically to Sections 2–6.

### 3. Page 4, Remark 1.6: spell out the prime-power contribution to the variance rate

**Classification: gap in the written justification of the rate; small and readily repaired.**

**Passage:** “its bound for the pairs \(n_1\bar n_1\equiv1\) is written for primes; prime powers contribute no more”.

**What needs adding:** The assertion is correct, but it is precisely the extra justification needed when reading the quantitative rate from Hughes–Rudnick’s proof. Their prime-inverse-pair argument gives \(O((\log q)^{-1/2})\); a sentence asserting that prime powers are harmless should be replaced by the short estimate below. I checked Theorem 4.1 and its proof, printed pages 7–8. [arxiv.org](https://arxiv.org/pdf/math/0208230?utm_source=chatgpt.com)

**Proposed replacement/proof:** Put \(L=\log q\). In an inverse pair \(2\le n,\bar n<q\),
\[
n\bar n\ge q+1.
\]
If one member is a proper prime power, there are
\[
\#\{p^a<q:a\ge2\}\ll \frac{\sqrt q}{\log q}
\]
choices for that member, and its inverse is unique. Since
\[
\frac{\Lambda(n)\Lambda(\bar n)}{L^2}\le1,
\qquad
|\widehat f|\le1,
\]
the total normalized contribution of these pairs is
\[
\ll q^{-1/2}\#\{p^a<q:a\ge2\}
\ll L^{-1}.
\]
The proper-prime-power part of the diagonal contributes \(O(L^{-2})\), because
\[
\sum_p\sum_{a\ge2}\frac{(\log p)^2}{p^a}<\infty.
\]

Thus both contributions are smaller than the claimed \(O(L^{-1/2})\) error. This fills the detail without weakening the rate.

### 4. Page 4, Remark 1.6: center Cantelli’s inequality at the exact mean

**Classification: imprecision.**

**Passage:** “applied to \(W_f-1-O(1/\log q)\)”.

**What is wrong:** The intended centering is clear, but an unspecified big-\(O\) term should not stand in for the mean when stating the probability inequality.

**Source checked:** Direct calculation from the mean and variance used in the remark.

**Proposed replacement:**

> Write \(\mu_q=\mathbb E_qW_f=1+O(L^{-1})\) and \(V_q=\operatorname{Var}_q(W_f)\). Under GRH, \(W_f\ge m(\chi)\). For sufficiently large \(q\), \(2-\mu_q>0\), and Cantelli’s inequality gives
> \[
> \Pr_q(m(\chi)\ge2)
> \le \Pr_q(W_f\ge2)
> \le \frac{V_q}{V_q+(2-\mu_q)^2}
> =\frac17+O(L^{-1/2}).
> \]

This leaves the conclusion unchanged.

### 5. Page 3, Remark 1.4(c): specify the complete weighting and the choice of \(\Phi\)

**Classification: imprecision.**

**Passage:** The opening description of primitive characters in \((Q,2Q)\), with each zero weighted by \(|\widehat\Phi(i\gamma)|^2\).

**What needs correction:** The paragraph gives the ordinate weight but omits the conductor weight \(W(q/Q)/\varphi(q)\). It also describes \(\Phi\) generically, whereas Chandee–Lee–Liu–Radziwiłł’s Theorem 1 selects
\[
\widehat\Phi(it)=\left(\frac{\sin t}{t}\right)^2.
\]
The resulting zero weight is therefore \((\sin t/t)^4\). Sono uses this same choice. [arxiv.org](https://arxiv.org/pdf/1211.6725?utm_source=chatgpt.com)

Chirre–Gonçalves–de Laat allow a suitable broader class but impose nonnegativity conditions on \(\Phi\) and its Mellin transform. Xu’s Proposition 3 uses the same conductor-weighted framework, with a nonnegative ordinate factor. The numerical constants quoted in the draft are valid downward truncations. [arxiv.org](https://arxiv.org/pdf/1810.08843?utm_source=chatgpt.com)

**Sources checked:** CLLR, Theorem 1 and the preceding definition of \(N_\Phi(Q)\); Sono, pages 20–21 and Theorem 1.1; CGL, Section 2.1 and Theorem 5; Xu, Proposition 3 and Section 8.3.

**Proposed replacement:** Define the statistic explicitly:
\[
\frac{
 \displaystyle\sum_q\frac{W(q/Q)}{\varphi(q)}
 \sum_{\chi\bmod q}^{*}
 \sum_{\gamma\ {\rm simple}}|\widehat\Phi(i\gamma)|^2
}{
 \displaystyle\sum_q\frac{W(q/Q)}{\varphi(q)}
 \sum_{\chi\bmod q}^{*}
 \sum_{\gamma}|\widehat\Phi(i\gamma)|^2
}.
\]
Then state the indicated choice or admissible class of \(\Phi\) for each cited result.

The important comparison in the existing paragraph—fixed physical ordinate weighting together with averaging over the modulus—is correct.

### 6. Page 3, Remark 1.4(c): distinguish the growing-height results more explicitly

**Classification: imprecision of context; the quoted bounds are not false.**

**Passage:** “Without hypothesis, Johns … \(0{,}9322\) for a weighted family and D’Souza … \(0{,}7235\) for an unweighted one.”

**What needs adding:** These statements follow a discussion of fixed ordinate weights, but concern different height regimes and different conductor averages.

Johns uses specified conductor weights, including \(Q^2/(q\varphi(q))\), on \(\eta Q\le q\le Q\), and a sharp window \((T,2T]\) at growing polylogarithmic heights. The choice of \(\eta\) depends on the desired accuracy. [GitHub](https://github.com/nic410/dirichlet-critical-zeros?utm_source=chatgpt.com)

D’Souza’s quoted bound concerns the unweighted primitive family \(1<q\le Q\), at \(T=(\log Q)^{r_0+\varepsilon}\), \(r_0\ge3\). The same release also reports the stronger constant \(0{,}9059137927\), using published zero-density estimates. I checked that this stronger statement is present, not its proof. [aiXiv](https://aixiv.science/abs/aixiv.261005.000002?utm_source=chatgpt.com)

**Sources checked:** Johns, Theorem 1.1; D’Souza, release v1.0, Theorems 1.1 and 1.2.

**Proposed replacement:**

> At growing polylogarithmic heights, with a sharp window \((T,2T]\), Johns obtains \(0{,}9322-\varepsilon\) with specified conductor weights on \([\eta Q,Q]\), for \(\eta\) sufficiently small in terms of \(\varepsilon\). D’Souza obtains \(0{,}7235-o(1)\) for the unweighted primitive family \(q\le Q\).

If the paragraph is intended to survey the strongest reported results, also mention D’Souza’s stronger statement, or explain why only the first theorem is being cited. Neither result anticipates Theorem 1.5.

### 7. Page 37, Section 8: distinguish the supplied numerical tests from the broader archive

**Classification: imprecision of reproducibility.**

**What needs clarification:** The attached `weight_checks.py` tests
\[
k\in\{2,3\},\quad T\in\{1/2,1,3\},\quad
\sigma\in\{0{,}3;\,0{,}1;\,0{,}03\}.
\]
It does not include \(T=10\), which appears in the paragraph describing the archive’s tests. This is not evidence that the broader claim is false; the archive may contain the additional cases.

Also, the script’s quantity called `c_k` is a sigma-dependent moment quotient. Definition 7.1 uses its supremum over sigma. The script’s smaller quantity gives a valid, sharper bound at the sampled sigma, but the notation differs.

None of those sampled sigmas satisfies admissibility with the actual global \(c_2\) or \(c_3\). Consequently, the script tests the unconditional pointwise and \(L^1\) estimates, rather than the conditional mass sandwich in Lemma 7.2(d).

**Source checked:** The attached script, by reading and execution, against Definition 7.1.

**Proposed replacement:** Identify which archived script supplies the \(T=10\) cases, denote the script’s coefficient by \(c_k(\sigma)\), and state which parts of Lemma 7.2 are being tested.

### 8. Pages 1, 4, and 36–38: simplify the journal presentation

**Classification: matter of style.**

**Issue:** Version 2’s strongest theorem appears after the older theorem and a substantial literature discussion, while Section 7 operates as a long series of replacements for earlier results. Section 8 then contains a detailed development and review history.

**Source checked:** The manuscript’s structure, especially the abstract, Theorems 1.1 and 1.5, and Section 8.

**Proposed replacement:** For a journal submission, I would:

- Lead with Theorem 1.5 and make the former height range a historical special case.
- Present Remark 1.6 as a short corollary of Hughes–Rudnick’s moments and Cantelli.
- Retain a concise AI-assistance and reproducibility statement, while moving model-by-model review narratives, search inventories, and record counts into the supplementary archive.
- Retain the explicit statement that the numerical test-function search does not prove optimality.

The present Section 8 is transparent about the limitations of its checks. My objection is to its length and placement, not to that disclosure.

## 2. Analytic checks: Tasks A–D

### A. Definition 7.1, Lemma 7.2, and Proposition 7.3

**The weight bounds check out with fixed \(k\).**

The strip estimate follows from
\[
\left|\frac14+(x+iy)^2\right|
\le
\left(\frac14+x^2\right)(1+2|y|)^2,
\]
together with
\[
|G_\sigma(x+iy-u)|
=e^{y^2/\sigma^2}G_\sigma(x-u).
\]
This gives precisely the factor in Lemma 7.2(a), including the subsequent substitution for \(\widetilde w(x'+it)\).

The ratio estimate
\[
r(t,u)\le1+2|t-u|+4|t-u|^2
\]
is correct. Applying it with \(t,u\) exchanged gives \(r\ge1/a\), where \(a=1+2|t-u|+4|t-u|^2\), and hence
\[
|r^k-1|\le a^k-1.
\]
This justifies the first part of the \(L^1\) comparison. The Gaussian boundary contribution \(2\sigma/\sqrt\pi\) is also correct.

The dependence of constants is as claimed:

- \(c_k,b_k,C_k\) depend only on fixed \(k\).
- The constants in the \(j\)-th weighted tail/moment estimate depend on \(k,j\).
- The explicit factors carry the dependence on \(T,\sigma\).
- The mass sandwich uses admissibility; it is not asserted for arbitrary triples.

For reference, the Gaussian moments give
\[
c_2=18+\frac{20}{\sqrt\pi},
\qquad
c_3=204+\frac{254}{\sqrt\pi}.
\]
The relevant polynomial has nonnegative coefficients in sigma after division by sigma, so its supremum on \(0<\sigma\le1\) occurs at sigma \(=1\).

In Lemma 7.2(e), the Fourier derivative estimate does not hide an inverse power of sigma: the Cauchy estimate contributes \(\sigma^m\le1\), and the required moments of \(\varphi_S\) are bounded by \(C_k(1+T)^4\). In part (f), the condition
\[
(1+T)^{2k}e^{-1/(2\sigma^2)}\le1
\]
is exactly what makes the global moment estimate uniform.

**The pole cancellation requires \(k\ge2\), and that is sufficient.** Before multiplication by the new weight, the relevant endpoint orders are:

| Integrand | Even \(\chi\), at \(s=0\) | Even \(\chi\), at \(s=1\) | Odd \(\chi\), at both endpoints |
|---|---:|---:|---|
| \(G_1\) | Holomorphic | At most 2 | Holomorphic |
| \(G_2\) | At most 2 | Holomorphic | Holomorphic |
| \(H\) in Proposition 2.4 | At most 2 | At most 2 | Holomorphic |
| \(\ell_\kappa(s)^2\) in Lemma 6.1 | At most 2 | At most 2 | Holomorphic |

For \(H\), the apparent third-order pole from \(\ell_0^3\) loses one order because of the simple trivial zero of the accompanying \(L\)-factor. There is no surviving third-order pole requiring \(k\ge3\).

Since \(\widetilde w\) is divisible by \((s(1-s))^k\), all the relevant endpoint residues vanish.

Finally, I found no surviving use of the old identities \(w\le1\) or \(\int w=|S|\) that invalidates Section 7. The retained Cauchy–Schwarz argument needs positivity only. The final counting argument correctly divides by \(1+c_2\sigma\), and the actual mass \(m(w)\) is retained until its asymptotic is needed.

### B. Lemma 7.4 through Proposition 7.7

**The bound \(K\le q^{7/\omega^2}\) is correct.**

The kernel calculation yields
\[
K=C_k(1+T)^4\sigma^{-1}
\exp\left(\frac5{2\sigma}+\frac{25}{4\sigma^2}\right).
\]
Put \(x=1/\sigma=L^{1/2}/\omega\). Then \(x\ge L^{1/4}\), and
\[
\log K
\le
\frac{25}{4}x^2+\frac52x
+\log x+4\log(1+L^A)+O_k(1).
\]
The margin
\[
7x^2-\frac{25}{4}x^2=\frac34x^2
\]
dominates all remaining terms uniformly in the stated range of omega. Thus the exponent 7 is sufficient.

The exponential factors have been accounted for:

| Factor | Where it enters | Treatment |
|---|---|---|
| \(e^{9/(4\sigma^2)}\) | Horizontal sides in Proposition 7.3 | Used with \(q\) fixed while contour height tends to infinity |
| \(e^{1/\sigma^2}\) | The line \(\Re s=3/2\) | Retained in Lemma 7.4, Proposition 7.7(a), and Lemma 7.14 |
| \(e^{1/(16\sigma^2)}\) | Small imaginary part of the Mellin variable | Dominated by the stated \(K\) |
| \(\exp(5/(2\sigma)+25/(4\sigma^2))\) | Three integrations by parts in the Fourier representation | Included explicitly in \(K\) |

The horizontal-contour factor is not an omitted error in \(q\): those integrals tend to zero for each fixed \(q\), before the asymptotic estimates are applied.

Proposition 7.6 introduces no exponential loss in \(1/\sigma^2\). Its representation is taken on the critical line and bounds the derivatives at 1 in terms of the actual mass:
\[
|\widehat W^{(i)}(1)|
\ll_k i!\,m(w)\bigl(\log(T+e^4)\bigr)^i.
\]

For Proposition 7.7:

- Part (a) retains the required \(e^{1/\sigma^2}\).
- Part (b) uses the weight through Mellin inversion and the bound involving \(K\).
- Part (c) correctly keeps the contour remainder as \(O(Kq^{1/2+\varepsilon})\).
- Part (d) is valid with its stated \(T\le L^A\). Every residue error carries \(m(w)\), and the separate \(Kq^{1/2+\varepsilon}\) remainder remains explicit. No unjustified lower bound on \(T\) is needed inside that proposition.

I found no additional sigma-dependent factor that destroys the range of fixed \(\theta<1/2\).

### C. Propositions 7.8–7.9, Lemma 7.10, and Corollary 7.11

**The explicit formula (7.2) is correctly normalized.**

The correct archimedean factor is
\[
\ell_\kappa(1/2+it)
=
\log(q/\pi)
+\Re\psi\left(\frac14+\frac\kappa2+\frac{it}{2}\right).
\]

The proof through the completed function \(\Xi(s,\chi)\) handles the trivial zeros correctly. The completed function has no extra zeros at \(0\) or \(1\), and the functional equation produces the sum of the two logarithmic derivatives involving \(\chi\) and \(\bar\chi\).

The absence of compact Fourier support causes no problem under (H). Shifting the Fourier integral to imaginary height \(\pm3/2\) gives
\[
|\widehat w(u)|\ll_w e^{-3|u|/2}.
\]
Consequently the prime-side summands are bounded by a constant times \(\Lambda(n)n^{-2}\), proving absolute convergence. The large constant \(c_w\) in (H) is used to establish the exact formula and convergence; it does not enter the quantified error in Proposition 7.9, which is bounded separately using (H′).

I also checked the discrepancy with the printed Hughes–Rudnick formula. The manuscript’s description is accurate: their displayed Gamma expression differs from the correctly normalized one used here. The direct proof in Proposition 7.8 resolves the issue.

**The family average and the condition \(\sigma_2^2L\ge4\) are correct.**

The character sum is
\[
\sum_{\chi\ne\chi_0}(\chi(n)+\bar\chi(n))
=
2(q-1)1_{n\equiv1\pmod q}-2
\]
when \((n,q)=1\), and zero otherwise.

For the progression sum, the condition \(\sigma_2^2L\ge4\) places the integral beyond the relevant Gaussian saddle and gives the stated decay. For the unrestricted sum, completing the square gives precisely the scale
\[
e^{1/(4\sigma_2^2)}\sigma_2^{-h-3}.
\]
I found no missing factor of \(q\), sigma, or \(L\) in Proposition 7.9.

**Lemma 7.10 is valid at bounded height, including \(t=0\).** The quarter-argument digamma functions are regular there. The bound by \(\pi\) for the parity difference follows from the displayed convergent series, and equality is attained at \(t=0\).

**The different auxiliary widths are handled correctly:**

| Weight | Gaussian width | Parameter used in Proposition 7.9 | Exponential term |
|---|---:|---:|---:|
| \(W_{\rm in}\) | \(\sigma\) | \(\sigma_2=\sigma\) | \(q^{1/(4\omega^2)}\) |
| \(W_{\rm out}\) | \(2\sigma\) | \(\sigma_2=2\sigma\) | \(q^{1/(16\omega^2)}\) |

The mass formulas also agree with the definitions.

For the final proof, the required sharp-window count is an **upper bound**:
\[
\sum_\chi N(T,\chi)
\le
(q-2)\frac{TL}{\pi}\bigl(1+o_{A,T_0}(1)\bigr).
\]
Equation (7.5) supplies it uniformly for every fixed \(T_0>0\). Its additive error, divided by \(qTL\), is bounded by
\[
\ll q^{-1+1/(4\omega^2)}L\frac{1+T}{T},
\]
which tends uniformly to zero. A two-sided counting asymptotic is not needed for the proportion argument.

### D. Lemma 7.12 through Theorem 7.17

**The continuous moments work without removing small \(|t|\).**

With
\[
z=\frac14+\frac\kappa2+\frac{it}{2},
\qquad \alpha=a/L,\quad\beta=b/L,
\]
the logarithm of the Gamma quotient is
\[
-(\alpha+\beta)\Re\psi(z)+O_C(L^{-2}).
\]
The trigamma bound in the half-plane \(\Re z\ge1/8\) justifies this uniformly at \(t=0\) as well as elsewhere. Thus
\[
X_\kappa(a/L,b/L,t)
=
e^{-(a+b)}
\left(1+O_C\left(\frac{\log(|t|+2)}L\right)\right).
\]

For \(|t|\) comparable with \(q\), that relative error is only \(O(1)\), which is consistent with the lemma. In the actual application \(|t|\le T+1\le L^A+1\), it tends uniformly to zero.

The use of \(L\) gives
\[
(b/L)\log y=b\theta
\]
exactly. The removable singularity at \(a+b=0\), and differentiation using the larger polydisc, are handled correctly.

The continuous-moment constants are
\[
\mathcal M^*(0,0)=1+\frac J\theta,
\qquad
\partial_a\partial_b\mathcal M^*(0,0)
=\theta I_2+\frac12+\frac{J}{3\theta},
\]
as claimed.

**The complement in Theorem 7.13 is absorbed correctly.** Its displayed bound is
\[
\ll qL^{11}(1+T)^{2k+1}\sigma e^{-1/(2\sigma^2)}
+O(q^{-1}).
\]
After division by \(qm(w)L^3\), this is bounded by a fixed power of \(L\) times \(e^{-\sqrt L/2}\). It is therefore \(O(1/L)\), and belongs within the stated relative error. The proof does not need to force it into the separate additive \(O(q^{1-\delta})\) error.

The errors assembled in Theorem 7.15 remain smaller than the main terms for each fixed \(\theta<1/2\). In particular,
\[
q^{1/2+\theta+7/\omega^2+2\varepsilon}
\]
retains a fixed power saving once \(q\) is sufficiently large, because \(7/\omega^2\to0\).

**The final passage to the sharp window is valid.** The factor \(1+c_2\sigma\) corrects the numerator for the loss of \(w\le1\); the \(W_{\rm out}\) comparison bounds all exterior zeros, with multiplicity; and \(W_{\rm in}\ge1\) includes zeros at the endpoints.

The uniform losses are controlled by
\[
O\left(
\sigma+\frac{\sigma}{T_0}
+\frac{\delta_\sigma}{T_0}
+\frac{\log(T+2)}L
\right)+o(1),
\]
plus the displayed explicit-formula errors divided by \(qTL\). With the specified
\[
\omega=\max(3,\log L),\qquad \sigma=\omega L^{-1/2},
\]
all tend uniformly to zero.

Finally, the limiting argument gives **exactly** \(19/27-o(1)\). For each accuracy \(\eta>0\), first choose a fixed \(\theta<1/2\) such that
\[
C_s(\theta,P_\theta)=1-(1+\theta)^{-3}>19/27-\eta/2,
\]
and then take \(q\) sufficiently large that the uniform error is below \(\eta/2\). This requires no uniform estimates for a \(q\)-dependent \(\theta\).

The resulting unspecified \(o(1)\) can depend only on \(q,A,T_0\), as stated. The proof supplies no general \(T_0(q)\to0\) conclusion, and the manuscript does not claim one. It also does not extend Corollary 1.3, whose separate multiplicity input retains its original height restriction. Remark 6.8 correctly describes the mechanism removing the lower-height restriction for the simple-zero theorem.

## 3. Remark 1.6 and the literature: Tasks E–F

### The central-point argument

The closed Fourier support is permitted: Hughes–Rudnick’s Theorem 4.1 explicitly allows \(\operatorname{supp}\widehat f\subseteq[-1,1]\). Their admissibility definition does not require \(f\) to be Schwartz. The Fejér function has the required decay. No shrinking of its support is needed. Their Theorem 3.1 supplies the stated mean. [arxiv.org](https://arxiv.org/pdf/math/0208230?utm_source=chatgpt.com)

The remaining calculation is exact:
\[
f(0)=\int_{\mathbb R}f=1,
\qquad
\int_{-1}^1|u|(1-|u|)^2\,du=\frac16.
\]
Under GRH, all summands in \(W_f\) are nonnegative, and the central zero contributes precisely \(m(\chi)\). Thus \(W_f\ge m(\chi)\), and the corrected Cantelli formulation in finding 4 gives \(1/7+O(L^{-1/2})\) for multiple central zeros.

The cited comparisons are substantially accurate:

| Citation | Result of the check |
|---|---|
| Murty | Zhao’s equation (9) independently attributes the stated mean bound to Murty. I could not verify the exact original theorem/page references directly. |
| Zhao, Theorem 4 | The displayed improvement to the mean multiplicity agrees with the manuscript. Section 4.5 specifically discusses Cantelli for the small-first-zero problem. |
| Bui–Pratt–Zaharescu, p. 3 | They explicitly record the earlier GRH benchmark \(1/4\) for the proportion of multiple central zeros. |
| Kandhil–Languasco–Moree, Theorem 6 | The statement requires GRH and their additional pair-correlation conjecture, and gives the quoted \(O(q^{1/2+\varepsilon})\) exceptional count. |

These checks are supported by the respective primary papers. [arxiv.org](https://arxiv.org/html/2503.15832v2?utm_source=chatgpt.com)

Bui–Pratt–Zaharescu also prove an almost-all at-most-simple result under an exceptional-character hypothesis. Its omission is not materially unfair in a paragraph comparing GRH-alone bounds, though a brief acknowledgement would improve completeness.

### Bounded height and novelty

I read the primary PDF of [Hua–Yang v2](https://arxiv.org/pdf/2608.16034), Theorem 2.1 and Remark 2.2. The revised description is correct: their result is unconditional, uses the unweighted family of the \(q-2\) nonprincipal characters, counts the denominator with multiplicity, and allows
\[
\frac{(\log\log q)^{1+\eta}}{\log q}\le T\le(\log q)^{A_0}.
\]
Their constants are \(0{,}672500703679\ldots\) and \(0{,}836250351839\ldots\). Bounded physical height is therefore already covered by that work.

Liu’s fixed ordinate weighting and the additional hypothesis needed for his stronger proportion are accurately described. [hexagonmath.org](https://hexagonmath.org/pdf/2611.00509v1?utm_source=chatgpt.com)

The numerical quotations from CLLR, Sono, CGL, and Xu are correct, subject to the weighting clarification above. Wu’s Theorem 2 gives the quoted \(0{,}66433\), with conductor weight \(\Psi(q/Q)/\varphi(q)\), for \((\log Q)^6\le T\le(\log Q)^A\), \(A\ge6\). [arxiv.org](https://arxiv.org/pdf/1206.1679?utm_source=chatgpt.com)

For Özlük, the broad description is supported by the original publisher abstract and the discussions in CLLR and Sono: it is an all-character, modulus-averaged weighted result. Its \(11/12\) statement must not be identified with the primitive-family \(11/12\) statistic; CLLR explain the loss when extracting a primitive-family conclusion. I did not obtain the complete original article. [sciencedirect.com](https://www.sciencedirect.com/science/article/pii/S0022314X96901018?utm_source=chatgpt.com)

I found no anticipation of the exact \(19/27\) result in the new fixed-modulus, sharp-window regime, or of the exact \(1/7\) bound for multiple central zeros. That is a result of the searches performed, not a proof of priority.

The defensible novelty descriptions are:

- **Theorem 1.5:** the improved \(19/27\) constant for one prime modulus, uniformly down to every fixed positive height, with a sharp window.
- **Remark 1.6:** an application of existing first and second moments to central multiplicity through positivity and Cantelli.

The manuscript’s present cautious language is consistent with these descriptions.

## 4. Numerical checks and Section 8

I completed the supplied weight and exterior-majorant scripts. The original explicit-formula script was started but stopped before its deeply nested quadrature finished; a separate complete recomputation was performed.

Sources: weight_checks.py wout_check.py ef_check.py

The sampled weight inequalities passed. The largest sampled \(w/W_{\rm out}\) was approximately \(0{,}0317\), agreeing with Section 8’s “at most \(0{,}032\)”. The largest sampled ratio
\[
\frac{\Psi_2(d)}{32e^{-d^2/(2\sigma^2)}}
\]
was approximately \(0{,}5482\).

For \(q=5,\ k=2,\ T=10,\ \sigma=1\), the independent explicit-formula recomputation gave:

| Quantity | Value |
|---|---:|
| Correct archimedean term | \(4{,}735811322362523\) |
| Zero sum | \(3{,}7441620555577635\) |
| Prime correction | \(0{,}991649266804759\) |
| Archimedean term minus prime correction | \(3{,}7441620555577644\) |
| Numerical residual | Approximately \(-8{,}9\times10^{-16}\) |
| Archimedean term using the printed HR Gamma expression | \(19{,}927921843719737\) |

Thus the reported values \(4{,}74\) and \(19{,}93\), and the numerical agreement in (7.2), are reproducible.

These remain floating-point checks without certified quadrature or truncation errors. Section 8 states that limitation adequately. I did not reproduce its separate height-24 computation or its test-function optimization search.

## Verdict

**The new analytic extension survives this review.** I would request the short proof clarification and the expository/contextual corrections above before acceptance, but I found no reason to weaken Theorem 1.5 or Remark 1.6.

### What I did not check

- I did not re-referee every unchanged arithmetic argument in Sections 2–6; I checked the dependencies and modifications needed by Section 7.
- I did not build or audit the cited Lean development, its identification with the classical \(L\)-functions, or the independent-checker records. The removal of GRH is therefore outside this review.
- I did not directly verify Murty’s original pages 430 and 436 or read the complete original Özlük article.
- I checked relevant statements and normalizations of the comparison papers, not all their proofs or computational certificates.
- I did not verify the full provenance archive, its historical review claims, or the non-exhaustive optimization experiments.
- I did not perform an exhaustive MathSciNet/zbMATH priority search or large-\(q\) zero computations.