# ChatGPT 6 Pro report on the arXiv edition of paper 1 (verbatim)

Received 7 December 2026 in https://chatgpt.com/c/6b171cf0-6210-83ed-a84f-fc9e7fdf5247 (worked 9 min 46 s), copied with the page's copy button. Memo: external-review/openai-review-prompt-paper1-arxiv.md. Text reviewed: external-review/paper1-arxiv-review/cgg-family-arxiv.pdf (commit 8399d8e). Assessment: external-review/openai-critique-paper1-arxiv.md.

---

## Overall assessment

**I found no fatal mathematical error in the reorganized proof.** The argument reaches the stated range \(T_0\le T\le(\log q)^A\), the optimization gives exactly \(19/27\), and the variance argument in Section 8 gives the claimed \(6/7-O((\log q)^{-1/2})\).

There is **one small, repairable gap in the presentation of a Cauchy estimate**, together with several imprecisions in constant dependence and the discussion of related work. I would request minor revisions as referee. Applying the arXiv moderator’s criteria, I would regard this as a **math.NT submission**, subject to ordinary endorsement and submission requirements.

Page numbers below refer to the **32-page submitted edition**, cgg-family-arxiv.pdf. The moderation assessment is my application of the published policies, not an actual arXiv decision.

# 1. Findings requiring correction or clarification

### 1. Page 23, proof of Lemma 5.8 — **Gap: the Cauchy circles leave the stated domain**

**Passages:** “use Theorem 5.6 with \(C_0=1\)” and subsequently “on the whole polydisc by Cauchy’s formula on circles of radius \(1/L\)”.

**What is wrong.** A circle of radius \(1/L\) centred at an arbitrary point with \(|\alpha|\le1/L\) can leave the polydisc on which the preceding bound was established. Thus the stated domain does not justify that particular extension across \(\alpha+\beta=0\). The problem is local and easily repaired; it does not undermine the moment estimate.

**Source checked.** The precise domains in Theorem 5.6 and Lemmas 5.7–5.8; direct application of Cauchy’s formula.

**Proposed replacement.**

> Apply Theorem 5.6 with \(C_0=3\), initially for \(L\ge24\). Establish the bound away from \(\alpha+\beta=0\) on this larger polydisc. For \(|\alpha|,|\beta|\le1/L\) and \(|\alpha+\beta|<1/(2L)\), apply Cauchy’s formula in \(\alpha\) on \(|\alpha'-\alpha|=1/L\); this circle remains in the larger polydisc and satisfies \(|\alpha'+\beta|>1/(2L)\). Estimate the derivatives at the origin on inner circles. The finitely many smaller primes are covered by continuity.

This preserves the stated bound. Alternatively, Lemma 5.7 already supplies sufficient bounds for the value and mixed derivative at the origin.

---

### 2. Page 30, proof of Lemma 8.2 — **Imprecision: the strip bound is not uniform in \(q\)**

**Passage:**  
\[
|w(x+iy)|\ll(1+|x|)^{-2}\qquad (|y|\le3/2).
\]

**What is wrong.** The global convention on page 5 does not allow an unmarked dependence on \(q\). Here
\[
w(z)=\left(\frac{\sin(Lz/2)}{Lz/2}\right)^2,
\]
and
\[
w(3i/2)
=\left(\frac{\sinh(3L/4)}{3L/4}\right)^2
\asymp \frac{q^{3/2}}{L^2}.
\]
Consequently the displayed strip estimate requires a \(q\)-dependent constant.

**Source checked.** Definition of the Fejér test on page 29, the standing convention on page 5, and direct evaluation at \(3i/2\).

**Proposed replacement.**

> For each fixed \(q\), \(|w(x+iy)|\ll_q(1+|x|)^{-2}\) uniformly on \(|y|\le3/2\). This suffices for the contour limit, in which \(q\) is held fixed.

The subsequent archimedean \(O(1/L)\) estimate is separately uniform. **No change to Proposition 8.1 is needed.**

---

### 3. Page 2, Remark 1.4, Bui–Pratt–Robles–Zaharescu — **Imprecision: the endpoint is not included**

**Passage:** “reach the length \(q^{51/101}\)”.

**What is wrong.** Their theorem permits a fixed exponent strictly smaller than \(51/101\). It does not assert the asymptotic at the endpoint.

**Source checked.** BPRZ, Theorem 1.1: its hypothesis is \(\kappa<1/2+1/202=51/101\). The stated imaginary-shift range is correct. [arxiv.org](https://arxiv.org/html/1808.10803v1?utm_source=chatgpt.com)

**Proposed replacement.**

> Bui, Pratt, Robles and Zaharescu [2, Theorem 1.1] treat lengths \(q^\kappa\) for every fixed \(\kappa<51/101\), for prime \(q\) and shifts whose imaginary parts are \(O(\log q)\).

---

### 4. Page 2, Remark 1.4, Kim’s inequality — **Imprecision: identify the optimization class**

**Passage:** “the pair-correlation bound of [16, Proposition 2.1] gives no proportion of simple zeros above \(0.6799036\)”.

**What is wrong.** The numerical implication is correct, but the wording is broader than the theorem supporting it. Kim bounds a particular extremal objective, EP1. This is a ceiling for the guarantee obtained through that objective, not for every possible argument incorporating pair-correlation information. Kim explicitly makes this distinction after Corollary A.2.

**Source checked.** Kim, Corollary A.2, printed page 26, and the explanatory paragraph on page 27. The result gives
\[
\mathcal C_1\ge1{,}3200964896831,
\]
hence
\[
2-\mathcal C_1\le0{,}6799035103169.
\] [hexagonmath.org](https://hexagonmath.org/pdf/2612.00309v1?utm_source=chatgpt.com)

**Proposed replacement.**

> Within the single-test EP1 optimization underlying [16, Proposition 2.1], Kim’s inequality [12, Corollary A.2] limits the resulting simple-zero guarantee to at most \(0{,}6799035103169\); see [16, Remark 5.1].

The citation to the earlier paper already provides some context, so I classify this as an imprecision rather than a substantive falsehood.

---

### 5. Page 29, introductory paragraph of Section 8 — **Imprecision: the older Markov bound is asymptotic**

**Passage:** the mean bound \(1/2+O(1/\log q)\) “bounds the proportion with \(m(\chi)\ge2\) by \(1/4\)”.

**What is wrong.** Applied to the displayed mean estimate, Markov gives
\[
\Pr(m(\chi)\ge2)\le\frac14+O(1/\log q),
\]
or a limiting upper proportion at most \(1/4\).

**Source checked.** Direct application of Markov to the mean estimate quoted in the manuscript. The comparison in Bui–Pratt–Zaharescu, page 3, uses the proportion in its asymptotic sense.

**Proposed replacement.**

> …which by Markov’s inequality bounds the proportion with \(m(\chi)\ge2\) by \(1/4+O(1/\log q)\).

This has no effect on the new variance argument.

---

### 6. Page 30, “The pairs \(S_2\)” — **Matter of style: explain the packing argument**

**Passage:** the estimate involving
\[
2L^2\sum_{k\le\pi(q)}(kq)^{-1/2}.
\]

**Issue.** The estimate is correct, but a reader could mistakenly think that the actual integers \(k=(n\bar n-1)/q\) have been proved to satisfy \(k\le\pi(q)\). They have not, and need not.

**Source checked.** The manuscript’s inverse-pair calculation and monotonicity of \(k^{-1/2}\).

**Proposed replacement.** Insert:

> There are at most \(\pi(q)\) prime choices of \(n\), and each positive integer \(k\) occurs at most twice. Arranging the occurring \(k\)’s in increasing order and using that \(k^{-1/2}\) decreases, …

This makes an economical and valid argument immediately transparent.

---

### 7. Pages 1 and 30–31, abstract and preparation note — **Matter of style: shorten the provenance discussion**

**Passages:** the abstract’s final sentence about the Lean theorem, and the account of successive model reviews in the closing note.

**Issue.** Neither is a mathematical error. The abstract would focus more clearly on the paper’s contribution if the external GRH development were discussed only in Remark 1.2. The detailed sequence of model reviews is less useful to a mathematical reader than the disclosure of assistance, the author’s responsibility, and the location of reproducible checks.

The existing sentence that model agreement is not independent verification is appropriate. The AI disclosure itself should remain: arXiv’s policy expressly calls for disclosure of significant generative-AI use and places responsibility on the human author. [arXiv info](https://info.arxiv.org/help/moderation/index.html?utm_source=chatgpt.com)

**Source checked.** The manuscript’s abstract and preparation note, arXiv’s AI policy, and the primary verification report cited in Remark 1.2.

**Proposed replacement.** Delete the abstract’s last sentence while retaining Remark 1.2. Condense the preparation note along these lines:

> The mathematics and text were developed with Anthropic’s Claude under the author’s direction. The author takes responsibility for every statement and proof. Numerical and exact-arithmetic checks, their scripts, and the checking record are archived with Zenodo version 2. These checks do not replace mathematical verification.

The final sentence about the absence of a human specialist’s review may remain if the author wishes to state that fact. **These are editorial recommendations, not prerequisites imposed by an AI prohibition.**

# 2. Task A: the reorganization and preservation of hypotheses

## 2.1. Pages 3–7: the strip, conjugations and contour identity

These changes are correct.

For even \(\chi\), the expansion in Lemma 2.1 is
\[
X(1-s,\bar\chi)
=\frac{2\tau(\bar\chi)}q
\left(\frac1s+\log\frac q{2\pi}-\gamma_E+O(s)\right).
\]
Using \(\tau(\chi)\tau(\bar\chi)=q\) gives
\[
L'(0,\chi)=\frac{\tau(\chi)}2L(1,\bar\chi).
\]
The conjugations in the displayed functional equations are important and are correctly printed.

Within
\[
-\frac12\le\Re s\le\frac32,
\]
the only trivial zero encountered is the simple zero at \(s=0\) for even characters. The stated poles of \(\ell_0\), and the absence of poles of \(\ell_1\) in this strip, are correct.

The pole-order argument in Proposition 2.4 also works:

| Integrand | Potential singularity | Why the weight removes it |
|---|---|---|
| \(G_1\) at \(s=1\), even parity | At most a double pole from \(\ell_0^2L\) | \(\widetilde w\) has a double zero |
| \(G_2\) at \(s=0\), even parity | At most a double pole from \(X(1-s,\bar\chi)(L'/L)(s,\chi)\) | The same double zero |
| \(H\) at \(s=1\), even parity | \(\ell_0^3L(1-s,\chi)\) has at most a double pole because \(L(0,\chi)=0\) | The same double zero |

Thus no endpoint residue is missing.

The horizontal estimate
\[
|\widetilde w(x+iU)|
\le81e^{1/\sigma^2}(1+4U^2)^2
e^{-(U-T)^2/\sigma^2}
\]
covers the entire strip. The parameters \(q,\sigma,T\) are fixed while \(U\to\infty\); the later limit \(\sigma\to0\) does not invalidate this contour argument.

Finally, expansion of \(G_2(1-s)\) gives the printed cancellation of the two terms involving \(3\ell^2L'L\). Together with
\[
I_2(\bar\chi)=\overline{I_2(\chi)},
\]
this produces precisely \(\mathcal M_1+\mathcal M_2-2\Re I_2\). I found no sign or conjugation error.

## 2.2. Pages 8–10: the kernel constants remain uniform

Theorem 3.5 states the decay estimate on
\[
\frac12\le\Re z\le\frac32.
\]
Its proof supplies
\[
\mathcal K
=(1+T)^4\sigma^{-1}
\exp\left(\frac5{2\sigma}+\frac{25}{4\sigma^2}\right).
\]
The coefficient \(25/4\) is correct: it comes from completing the square after the third integration by parts.

With
\[
\sigma=\frac{\omega}{\sqrt L},\qquad
\omega=\max(3,\log L),
\]
one obtains
\[
\log\mathcal K
=\frac{25L}{4\omega^2}
+\frac{5\sqrt L}{2\omega}
+4\log(1+T)
+\log(\sqrt L/\omega).
\]
The difference between the desired exponent and the leading term is
\[
\left(7-\frac{25}{4}\right)\frac L{\omega^2}
=\frac{3L}{4\omega^2}.
\]
For \(T\le L^A\), this eventually absorbs all the remaining terms, including the logarithm of any fixed implied constant.

Therefore
\[
\mathcal K\le q^{7/\omega^2}
\]
is valid with the asserted dependence on \(A\). Replacing explicit constants by \(\ll\) has not hidden a harmful dependence on \(\sigma\).

No step here requires \(T\to\infty\).

## 2.3. Pages 12 and 14: Titchmarsh and conductor uniformity

I checked Titchmarsh, second edition, §14.2, printed pages 336–337. The cited proof does use Borel–Carathéodory followed by the three-circles theorem, and equations (14.2.5)–(14.2.6) supply bounds for both \(\zeta\) and \(1/\zeta\). [sites.math.rutgers.edu](https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf?utm_source=chatgpt.com)

The adaptation in Lemma 4.7 is adequate. It identifies the needed inputs:

- an analytic branch of \(\log L(s,\psi)\) on \(\Re s>1/2\);
- an Euler-product bound on \(\Re s\ge1+\eta\), independent of the conductor;
- a polynomial bound in \(K(|t|+3)\) on a fixed strip, obtained from partial summation.

Those inputs allow \(\log t\) in the classical argument to be replaced by \(\log(K(|t|+3))\). The resulting subpower estimate is uniform in \(K\). Cauchy circles for the derivative bounds stay within the indicated zero-free half-plane.

Lemma 4.11 separately handles the pole of \(\zeta\) at \(1\), as it must. **I would not ask for a long reproduction of the classical proof.**

## 2.4. Pages 16–18: Lemma 4.15 and the residue table

The residue at \(w=-w'\) has been correctly retained. It cannot be put into an error carrying a negative power of \(y\), because
\[
y^{w+w'}=1
\]
there.

The manuscript instead obtains the correct logarithmic saving. The factors contribute:

\[
\begin{array}{c|c}
\text{Source} & \text{Size}\\ \hline
\text{Three Cauchy differentiations} & L^3\\
\zeta(s+\alpha)\zeta(s+\beta)\zeta(s+\gamma)/\zeta(s) & L^2\\
\text{Two taper prefactors} & L^{-2}\\
\text{\(s\)-residue integral, including }(s-1)^i & qL^{-i-1}
\end{array}
\]

Their product is
\[
qL^{2-i},
\]
exactly within the required error for \(\nu=2\). The remaining \(w'\)-integral converges absolutely. The other displaced terms gain \(y^{-1/20}\). The order of the contour shifts and the inequalities among the small radii account for the relevant poles.

I also independently expanded the rational model in Proposition 4.16. The six rows of its table sum to
\[
-\frac1{12},\quad
\theta\int_0^1P^2,\quad
-\frac{\theta^2}{2}\left(\int_0^1P\right)^2,\quad
-\frac1{24\theta}\int_0^1(P')^2,\quad
\frac16,\quad
\frac\theta2\int_0^1P^2-\frac\theta2\int_0^1P.
\]
Consequently
\[
Q_2^{(0)}
=\frac1{12}
-\frac\theta2\int_0^1P
+\frac{3\theta}{2}\int_0^1P^2
-\frac{\theta^2}{2}\left(\int_0^1P\right)^2
-\frac1{24\theta}\int_0^1(P')^2,
\]
as printed. The first-moment calculation gives
\[
Q_1^{(0)}=\frac12-\theta\int_0^1P.
\]

**No correction is needed to Lemma 4.15 or the table.**

## 2.5. Pages 19–23: Lemma 5.2 and the continuous moments

Lemma 5.2 survives the relevant uniformity checks.

The gamma poles lie at \(\Re u\le-3/8\). The exponential portion of the gamma quotient does not grow dangerously when \(\Im u\) approaches either \(t\) or \(-t\); the supplied polynomial factor covers the possible imbalance between the two gamma arguments. Compact ranges near \(t=0\) are harmless.

The condition \(|t|\le q\) in the bound for \(X_\kappa\) is retained where that bound is used. The estimate
\[
|\ell_0(1/2+it)-\ell_1(1/2+it)|\le\pi
\]
follows from the digamma series and
\[
\psi(3/4)-\psi(1/4)=\pi.
\]

In Theorem 5.6, the two extra zeta poles in the approximate functional equation cancel with the stated gamma-factor identity. The remaining integrals on \(\Re u=-1/4\) have the advertised size.

For Theorem 5.9, the Gaussian complement contains
\[
e^{-1/(2\sigma^2)}
=\exp\left(-\frac{L}{2\omega^2}\right),
\]
which dominates every fixed negative power of \(L\). The argument therefore remains valid at bounded positive \(T\). The local repair to Lemma 5.8 identified above supplies the only correction I would require here.

## 2.6. Pages 24–26: the explicit formula and zero counts

The normalization is correct:
\[
\frac1{2\pi i}\int_{(1/2)}
n^{-s}\widetilde w(s)\,ds
=n^{-1/2}\widehat w(\log n).
\]

Section 6 uses the lines \(2\) and \(-1\), rather than \(3/2\) and \(-1/2\). This is legitimate: it is a separate contour argument for the completed function \(\Xi\), whose gamma poles are cancelled by the trivial zeros. It does not introduce an inconsistency into Proposition 2.4.

The two terms in Proposition 6.2 have the correct sizes. In particular, character orthogonality leaves the progression \(n=jq+1\), and the factor of \(q\) from the character sum is accounted for. With the respective Gaussian widths, the unrestricted prime-sum errors contain
\[
q^{1/(4\omega^2)}
\quad\text{and}\quad
q^{1/(16\omega^2)}.
\]
After division by \(qTL\), these tend to zero uniformly for \(T\ge T_0\).

I checked the footnote concerning Hughes–Rudnick’s printed gamma term. Its normalization criticism is accurate against the primary arXiv text; the manuscript’s \(\ell_\kappa\) is correctly normalized. The mean and variance conclusions being used from Hughes–Rudnick remain applicable. [arxiv.org](https://arxiv.org/pdf/math/0208230?utm_source=chatgpt.com)

# 3. Task B: does Section 7 prove exactly Theorem 1.1?

**Yes, after the local Cauchy-domain repair above.**

## 3.1. Lemma 7.1: the progressions are correct

After separating \(n=1\), the remaining integers in the two residue classes satisfy
\[
n=jq\pm1\ge jq/2,\qquad j\ge1.
\]
Thus the progression contribution is bounded by
\[
q\sum_{j\ge1}(jq/2)^{-3/2+\epsilon}
e^{1/\sigma^2}(1+T)^3L^2
\ll
q^{-1/2+\epsilon}
e^{1/\sigma^2}(1+T)^3L^2.
\]
The principal-character subtraction is separately present and contributes within the larger displayed error.

The \(n=1\) integral may be moved to the critical line: the double pole of \(\ell_0^2\) at \(s=1\) is cancelled by the double zero of the weight.

## 3.2. The constants are exact

Write
\[
I=\int_0^1P,\qquad J=\int_0^1(P')^2.
\]
The combination of the discrete and continuous terms gives
\[
\lambda(\theta,P)
=\frac13+\theta I+\theta^2I^2+\frac{J}{12\theta}
=\left(\frac12+\theta I\right)^2+\frac1{12}+\frac{J}{12\theta}.
\]
Hence
\[
C_s(\theta,P)
=\frac{(1/2+\theta I)^2}{\lambda(\theta,P)}.
\]

The fixed-\(I\) minimization of \(J\), followed by the one-variable optimization, correctly yields
\[
P_\theta(x)=-\theta x^2+(1+\theta)x,
\qquad
C_s(\theta,P_\theta)=1-(1+\theta)^{-3}.
\]

At the limiting value \(\theta=1/2\),
\[
P_{1/2}(x)=-\frac12x^2+\frac32x,
\]
and
\[
I=\frac7{12},\qquad
J=\frac{13}{12},\qquad
\frac12+\theta I=\frac{19}{24}.
\]
Therefore
\[
\boxed{\lambda=\frac{57}{64}},
\qquad
\boxed{\frac{(19/24)^2}{57/64}=\frac{19}{27}}.
\]

There is no numerical or normalization discrepancy here.

## 3.3. Removing the weight works at bounded height

The two pointwise comparisons used in Theorem 7.6 are sufficient:
\[
W_{\rm out}(t)\ge w(t)\quad(|t|>T),
\qquad
W_{\rm in}(t)\ge1_{[-T,T]}(t).
\]
The proof of the first comparison covers both \(d\le\sigma\) and \(d>\sigma\), where \(d=|t|-T\).

For fixed \(\theta<1/2\), the smoothing losses are bounded by
\[
O\left(
\frac{\omega\sqrt{\log L}}{\sqrt L}(1+T_0^{-1})
+\frac{A\log L}{L}
\right),
\]
together with errors tending to zero uniformly in \(T\). Since \(\omega=\max(3,\log L)\), this tends to zero.

The other principal errors have powers such as
\[
q^{1/2+\theta+7/\omega^2+2\epsilon},
\qquad
q^{\theta+1/\omega^2}L^C,
\qquad
q^{1-\delta}.
\]
For fixed \(\theta<1/2\), sufficiently small fixed \(\epsilon\), and large \(q\), these are negligible relative to the relevant main terms. The lower bound
\[
m(w)\ge T_0/(2\pi)
\]
prevents a loss at the bottom of the height range.

## 3.4. The final \(o(1)\) has the claimed dependence

The manuscript correctly fixes an approximation tolerance, chooses a fixed \(\theta<1/2\), and then lets \(q\to\infty\). It does not insert \(\theta=1/2\) into an estimate proved only for \(\theta<1/2\).

More explicitly, given \(\eta>0\), choose \(\theta\) so that
\[
C_s(\theta,P_\theta)>\frac{19}{27}-\frac\eta2.
\]
Theorem 7.6 then supplies a threshold \(q_0(\eta,A,T_0)\) beyond which the remaining uniform loss is at most \(\eta/2\). This is exactly the quantifier statement needed for an \(o(1)\) depending only on \(q,A,T_0\).

**It does not supply an explicit rate for the final optimized \(19/27-o(1)\).** The paper does not claim such a rate.

## 3.5. Corollary 1.3

The multiplicity inequality
\[
6\ge5k-k^2+2\,1_{k=1}
\]
is valid for every integer \(k\ge1\). Summing it gives
\[
6N_d\ge5N-N^*+2N_s.
\]
Thus the constant
\[
\frac{5-c_0}{6}+\frac{19}{81}
\]
is correct and exceeds \(0{,}847773\).

The quoted error from [16] tends to zero in the corollary’s stated range:
\[
E_2\ll_A
\frac{\log\log q}{(\log q)^{\epsilon_0}}
+\frac1{\log q}.
\]
The corollary legitimately has a narrower height range than Theorem 1.1. Its derivation does not establish that stronger distinct-zero proportion for bounded \(T\).

# 4. Task C: Section 8

**The variance calculation and the use of Cantelli are correct.** In particular, the inverse pairs and proper prime powers have not been omitted.

Set
\[
a_n=\frac{\Lambda(n)}{\sqrt n}\,
\widehat f\left(\frac{\log n}{L}\right).
\]
Because \(\widehat f(u)=(1-|u|)_+\), only \(2\le n\le q-1\) contribute. Exact averaging over the non-principal characters gives
\[
\left\langle\chi(n_1)\overline{\chi(n_2)}\right\rangle
=\frac{(q-1)1_{n_1=n_2}-1}{q-2},
\]
and
\[
\left\langle\chi(n_1)\chi(n_2)\right\rangle
=\frac{(q-1)1_{n_1n_2\equiv1\pmod q}-1}{q-2}.
\]
Consequently
\[
\left\langle(W^{\rm osc})^2\right\rangle
=
\frac{2(q-1)}{(q-2)L^2}(S_1+S_2)
-\frac4{(q-2)L^2}\left(\sum_n a_n\right)^2
\]
has the correct factors and signs.

### The diagonal

Proper prime powers contribute \(O(1)\), since
\[
\sum_p(\log p)^2\sum_{a\ge2}p^{-a}<\infty.
\]
Partial summation for the primes gives
\[
S_1
=L^2\int_0^1u(1-u)^2\,du+O(L)
=\frac{L^2}{12}+O(L).
\]
Its normalized contribution is therefore
\[
\frac16+O(L^{-1}).
\]

### The inverse pairs

For two primes \(n,\bar n\), the product
\[
n\bar n=1+kq
\]
determines the unordered pair. Thus each \(k\) occurs at most twice, and the decreasing-weight argument gives
\[
S_{2,\mathrm{primes}}
\ll L^2\sum_{k\le\pi(q)}(kq)^{-1/2}
\ll L^{3/2}.
\]

There are \(O(\sqrt q/L)\) proper prime powers below \(q\). Since inversion is injective, pairs having at least one proper prime power have the same order of cardinality, with a harmless factor two. Each term is at most
\[
L^2/\sqrt{q+1},
\]
so their total is \(O(L)\).

The subtracted principal-character term is \(O(L^{-2})\). Hence
\[
V_q=\frac16+O(L^{-1/2})
\]
follows with the claimed rate.

### The Fejér explicit formula and centering

Hughes–Rudnick’s admissibility conditions include this Fejér function, and their variance theorem allows the closed Fourier-support interval \([-1,1]\). There is no missing strict-support margin. [arxiv.org](https://arxiv.org/pdf/math/0208230?utm_source=chatgpt.com)

The Fourier scaling
\[
\widehat w(u)=L^{-1}\widehat f(u/L)
\]
is correct. After the fixed-\(q\) strip-bound clarification in finding 2, the contour argument is valid. The archimedean term gives \(1+O(1/L)\) uniformly in \(\chi\).

The manuscript then centres at the **exact mean** \(\mu_q\), not at its limiting value. With
\[
a=2-\mu_q=1+O(1/L)>0,
\]
Cantelli yields
\[
\Pr(W_f-\mu_q\ge a)
\le\frac{V_q}{V_q+a^2}
=\frac17+O(L^{-1/2}).
\]
Under GRH, \(W_f\ge m(\chi)\), so
\[
\Pr(m(\chi)\ge2)\le\frac17+O(L^{-1/2}).
\]
This proves Proposition 8.1 exactly as stated.

# 5. Task D: presentation, level and related work

## What I would retain, shorten and add

The level is broadly appropriate for a technical analytic-number-theory paper. The elementary-looking estimates for the special weight deserve space because their dependence on \(\sigma\) is essential.

I would specifically **retain**:

- the endpoint pole-order discussion in Proposition 2.4;
- the explicit \(\sigma\)-dependence in Theorem 3.5;
- the conductor-uniformity explanation in Lemma 4.7;
- the \(w=-w'\) residue paragraph;
- the residue table;
- the inverse-pair and prime-power argument in Section 8.

Those are useful audit points.

I would **shorten the preparation note**, as described above. I would not restore long proofs of the classical complex-analysis results behind Titchmarsh, nor replace the necessary uniform gamma estimates with an unqualified reference to Stirling.

The most useful addition would be a short summary immediately before Theorem 7.2 listing the error scales that are absorbed for fixed \(\theta<1/2\). The proof already contains this information; presenting it compactly would make the preservation of uniformity easier to verify.

## Remark 1.4: source-by-source assessment

| Work | Assessment |
|---|---|
| **Hua–Yang** | Correct for version 2: the stated range, the constants \(0{,}6725007\) and \(0{,}8362503\), and inclusion of bounded positive \(T\) match Theorem 2.1, (2.4a), and Remark 2.2. I would specify **arXiv:2608.16034v2**, since the earlier version had a narrower range. I checked the available primary copy: hua.pdf. |
| **CLLR** | Correct: primitive characters, modulus weight \(W(q/Q)/\varphi(q)\), and zero weight \(|\widehat\Phi(i\gamma)|^2\), with \(\widehat\Phi(ix)=(\sin x/x)^2\). The resulting zero weight is the fourth power of the sinc function. :chatgpt-content-reference{index="6"} |
| **Sono** | Correct. The same weight is used. The source gives \(0{,}93228262\ldots\), so the manuscript’s \(0{,}9322\) is a safe downward truncation. [cambridge.org](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/81C4FBD102C0E233CEE7CB867CD1DD2B/S0004972715000623a.pdf/a-note-on-simple-zeros-of-primitive-dirichlet-l-functions.pdf?utm_source=chatgpt.com) |
| **Chirre–Gonçalves–de Laat** | Correct: the \(0{,}9350\) result is in the CLLR framework, with the stated admissible weight. [arxiv.org](https://arxiv.org/html/1810.08843v2?utm_source=chatgpt.com) |
| **Xu** | Correct: Proposition 3 gives \(0{,}93508798998\) for the weighted primitive family. The manuscript’s \(0{,}93508\) is safe. [arxiv.org](https://arxiv.org/html/2611.34546v2?utm_source=chatgpt.com) |
| **Wu** | Correct constant and height range. “A smooth weighted average over \(q\le Q\)” would be more precise; the source has \(A\ge6\). [arxiv.org](https://arxiv.org/pdf/1206.1679?utm_source=chatgpt.com) |
| **Kim** | Correct number and relevant citation, with the scope correction in finding 4. |
| **BPRZ** | Correct modulus and shift regime, with the strict-exponent correction in finding 3. |
| **Dickinson** | Correct: the results integrate in height, require \(T\gg q^\epsilon\), and have the stated strict length exponents. This height regime differs materially from bounded and polylogarithmic height. [arxiv.org](https://arxiv.org/html/2211.06264v1?utm_source=chatgpt.com) |

**The account is fair overall.** It distinguishes the larger percentages obtained with modulus and zero weights from the present unweighted count at one prime modulus.

Also, a stronger continuous twisted second moment would not by itself improve this paper’s final constant: the discrete non-principal-character estimate in Proposition 4.10 still imposes its own \(\theta<1/2\) restriction. The introduction correctly identifies both restrictions.

# 6. Task E: the arXiv assessment

## Classification

The subject is unambiguously **math.NT**: Dirichlet \(L\)-functions, mollified moments, zero multiplicities and character averages. The published taxonomy explicitly includes analytic number theory in math.NT; math.GM concerns material of general interest or topics not covered elsewhere. [arxiv.org](https://arxiv.org/category_taxonomy?utm_source=chatgpt.com)

I see no subject-based reason for reclassification to math.GM.

## The GRH statement needs to be assessed against the actual sources

I checked the cited MIT report. It explicitly gives the theorem
\[
L(\chi,s)=0,\quad 0<\Re s<1
\quad\Longrightarrow\quad
\Re s=\frac12
\]
for all Dirichlet characters, and reports compilation, axiom checks, independent proof checking and comparison of the theorem statements. Its stated scope is Dirichlet \(L\)-functions. [math.mit.edu](https://math.mit.edu/~drew/grh/?utm_source=chatgpt.com)

The Lean community’s joint statement corroborates the RH development and directs readers to that verification report. The MIT report is the more precise citation for the **Dirichlet** statement used here. [Lean community blog](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/?utm_source=chatgpt.com)

Accordingly, **I would not flag Remark 1.2 as an unsupported claim merely because it concerns GRH**. I did not independently build or check the development. The paper’s formulation under GRH makes the analytic theorem assessable independently of importing that external result.

## Features that could weigh against acceptance, and the smallest response

ArXiv distinguishes moderation from peer review and requires suitable scholarly content and presentation. Its AI policy calls for disclosure and human responsibility; it does not impose an automatic exclusion for disclosed AI assistance. [arXiv info](https://info.arxiv.org/help/moderation/index.html?utm_source=chatgpt.com)

| Feature | My assessment | Smallest useful change or action |
|---|---|---|
| **Independent researcher with no arXiv record** | This creates an endorsement issue, not a mathematical objection or a reason for math.GM. | Obtain the required endorsement. No change to the author’s truthful affiliation is needed. |
| **Mathematics and text produced with AI** | This can reasonably prompt scrutiny of correctness and references. The present disclosure and responsibility statement address the policy issue. | Keep the disclosure; make the technical corrections listed above. |
| **No human specialist has checked the paper** | It limits the evidential value of the checking history. It is not, by itself, a demonstrated defect in the argument. | A specialist’s reading would strengthen confidence. The manuscript should continue to make only factual claims about its checks. |
| **Detailed model-review narrative** | It can distract from the mathematical evidence and appear to serve as a substitute for it, although the note expressly disclaims independent verification. | Condense the note as in finding 7. |
| **Prominent assertion that GRH is a theorem** | Extraordinary and therefore likely to attract attention, but the cited primary report supports the specific attribution. | Keep the conditional theorem statement and the precise reference in Remark 1.2; optionally remove the abstract’s final sentence. |
| **Dependence on the author’s Zenodo paper for Corollary 1.3** | This is a genuine external dependency deserving verification. The hosting platform itself is not evidence against the result. | Keep the version-specific DOI, exact theorem locator and explicit input inequality. Ensure the cited version is accessible. |
| **Other Zenodo or recent preprint references** | Their relevant statements need to be identifiable and accurately represented. I found no fabricated reference among those checked. | Pin versions where the quoted statement changed, especially Hua–Yang. |
| **Small proof and citation imprecisions** | These modestly weaken preparation quality, but do not indicate that the paper needs a new mathematical argument. | Repair findings 1–5. |
| **Earlier publication on Zenodo** | The disclosed version history does not itself create a subject or originality objection to an arXiv edition of the same work. | Identify the relationship to the earlier versions clearly. The current note substantially does this. |

For a first submission, arXiv’s current endorsement guidance requires endorsement and provides a personal-endorsement route through an established author. Endorsement itself is not peer review. [arXiv info](https://info.arxiv.org/help/endorsement.html?utm_source=chatgpt.com)

A rejection or hold could still result from a moderator’s assessment of scholarly interest or readiness; I cannot predict an individual decision. **On the evidence I examined, however, I would not impose a special hold on account of the author’s independence, disclosed AI use, Zenodo references, or the accurately attributed Lean result.**

# 7. Verdicts and limits

## Referee verdict

**Minor revision.** The direct proof appears sound. The reorganization preserves the essential hypotheses and uniformity. The constants \(19/27\) and \(57/64\), the sharp-cutoff argument, and Proposition 8.1 pass the checks described above. Repair the local Cauchy-domain gap and the listed imprecisions before treating this edition as final.

## Moderator verdict

**Accept in math.NT, assuming ordinary endorsement and technical submission requirements are satisfied.** I would recommend the small corrections before submission, but I found no substantive basis for math.GM reclassification or a special hold arising from the features specified in the question.

## What I did not check

- I did **not** build the Lean development, replay its proof exports, or independently audit Mathlib. I checked the cited primary verification reports and their stated theorem scope.
- I did **not** perform a line-by-line comparison against every earlier Zenodo edition. This was an independent assessment of the submitted edition and the changes identified in the question.
- I did **not** freshly referee the complete proof of [16]. I checked the use of its quoted multiplicity estimate and the resulting corollary; I could not confirm the exact deposited version through direct retrieval.
- I did **not** verify every proof in the related-work references. The checks there concerned statements, hypotheses, weights, ranges and relevant normalizations.
- I did **not** rerun the author’s numerical scripts, Kim’s certificate computations or Xu’s certificate computations.
- I did **not** independently reproduce every part of the original CGG argument. The family calculations and residue constants supplied in this paper were checked directly.
- I did **not** conduct an exhaustive priority search, inspect an arXiv submission account, or test the eventual LaTeX submission bundle.