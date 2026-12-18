# ChatGPT 6 Pro referee report on paper 2 (verbatim)

Received 7 December 2026 from https://chatgpt.com/c/6b16a06f-1878-83ed-b199-1249eabe3bbd (ChatGPT 6 Pro, highest reasoning setting, worked 10 min 58 s), on the memo external-review/openai-review-prompt-paper2.md. Copied with the page's copy button; nothing edited below the line. Assessment: external-review/openai-critique-paper2.md.

---

# Referee report

**The new argument appears to establish the claimed transfer, subject to the mollified-moment results imported from [P1], but the draft needs several corrections.** I found no obstruction arising from theta + psi > 1, no missing leading prime-power contribution, and no loss of the stated lower height range in the final deduction. The certificate reproduces the requested rational number exactly.

There are nevertheless two literal mathematical errors in auxiliary statements or estimates: Proposition 5.1 allows Gaussian widths for which its asserted bound is false, and an intermediate estimate in Lemma 2.2 has a logarithmic factor that can be negative. Both have local repairs that preserve the application. Remark 1.3 also misidentifies the height scale in the Chandee–Lee–Liu–Radziwiłł comparison.

Page numbers below refer to the printed pages of xu-family.pdf. I use **[P1]** for the attached cgg-family(1).pdf.

## Findings requiring correction or clarification

### 1. Page 14, Proposition 5.1: the Gaussian width is insufficiently restricted

**Classification: error — false as stated, harmless after correction in the application.**

**What is wrong.** The proposition assumes only sigma >= 1 and T2 <= L^A. Its proof uses
\[
\int_{\mathbb R}
 \log^2(q(|t|+2))\,|\widetilde w(c+it)|\,dt
 \ll T_2L^2.
\]
This is not uniform for unrestricted sigma. When sigma is much larger than T2, the Gaussian spreads the weight to ordinates comparable with sigma, and the logarithmic factor involves log(q sigma).

This is more than a defect in the proof. Fix a prime p0 for which the witness coefficient is nonzero, and take
\[
\alpha_2(n)=\mathbf 1_{n=p_0},\qquad \alpha_0(n)=\alpha_1(n)=0.
\]
The principal-character term being subtracted contains
\[
\frac{y_{p_0}}{p_0}\frac{1}{2\pi i}
 \int_{(c)}\ell_0(s)^2\widetilde w(s)\,ds.
\]
For fixed q, T1 and T2, this grows proportionally to
\[
\frac{T_2-T_1}{L}\log^2(q\sigma)
\]
as sigma tends to infinity. Moving the line to Re s = 1/2 makes the growth transparent; the residue correction tends to zero. The asserted O(T2 Y L^7) bound is independent of sigma and therefore cannot cover this example.

**Source checked.** [P1], Definition 2.2, Lemma 2.3(a), and the gamma-factor estimates used in Lemma 5.2(d).

**Proposed replacement.** Begin the proposition:

> Let (sigma, T1, T2) be A-admissible.

Alternatively, add sigma <= T2 to the existing assumptions. Full admissibility is the cleaner formulation because Proposition 4.3 already assumes it. **This correction changes neither the application nor the final theorem.**

### 2. Page 5, proof of Lemma 2.2: a Gaussian-sum estimate has the wrong logarithmic factor

**Classification: error — a false intermediate inequality with a straightforward repair.**

**What is wrong.** The proof claims
\[
\sum_m\frac{\Lambda(m)}{\sqrt m}
 \exp\!\left(-\frac{\log^2(mn/n')}{8}\right)
 \ll
 \left(\frac{n'}n\right)^{1/2}
 \left(1+\log\frac{n'}n\right).
\]
There is no ordering restriction on n and n'. For example, n = 7 and n' = 2 make the expression on the right negative, while the left side is positive.

**Source checked.** Direct examination of the displayed sum, using the Fourier transform in Lemma 2.1.

**Proposed replacement.**
\[
\sum_m\frac{\Lambda(m)}{\sqrt m}
 \exp\!\left(-\frac{\log^2(mn/n')}{8}\right)
 \ll
 \left(\frac{n'}n\right)^{1/2}
 \left(1+\log^+\frac{n'}n\right).
\]
Using \(1+|\log(n'/n)|\) would also suffice. Logarithmic subdivision proves this bound; when n'/n <= 1, the Gaussian tail gives the required decay. Since both indices are at most Y, the subsequent estimate still closes with the available factors of L.

### 3. Page 14, Proposition 5.1 and proof (iii): the coefficient at n = 1 is omitted from the hypothesis

**Classification: imprecision in the generic statement.**

**What is wrong.** The coefficient condition is imposed only for n >= 2, whereas the principal-character estimate sums over all n. The majorant involving log^2 n also vanishes at n = 1.

In the actual application,
\[
\alpha_2(1)=b(1)=P(1),
\]
so the missing coefficient is bounded. The generic proposition should say so.

**Source checked.** Proposition 4.3, where the coefficients are identified, and [P1], Lemma 6.1.

**Proposed replacement.** Require
\[
|\alpha_j(n)|\le C\tau_3(n)\log^2(2n)\qquad(n\ge1),
\]
and use the same majorant in proof (iii). A separate assumption \(|\alpha_j(1)|\le C\) is equally adequate.

### 4. Page 14, proof of Proposition 5.1(ii): the gamma-factor bound is asserted on too large a strip

**Classification: imprecision — the displayed uniform bound is false on the stated region.**

**What is wrong.** The passage asserts
\[
|\ell_\kappa(s)|\ll\log(q(|t|+2))
\]
throughout \(1<\Re s\le3/2\). For even characters,
\[
\ell_0(s)=\frac1{s-1}+a_0+O(s-1),
\]
so this cannot hold uniformly as s approaches 1 from the right.

**Source checked.** [P1], Lemma 2.1(b).

**Proposed replacement.**

> The integrand is holomorphic on 1 < Re s <= 3/2. On the contour slab c <= Re s <= 3/2, the bound \(|\ell_\kappa(s)|\ll\log(q(|t|+2))\) holds.

Here c = 1 + 1/L. This is precisely the slab used by the argument, so the contour shift remains valid.

### 5. Page 2, Remark 1.3: the CLLR/Xu family does not restrict ordinates to O(1/log Q)

**Classification: error in the comparison.**

**Passage:** “its zeros have height O(1/log Q)”.

**What is wrong.** The CLLR count uses a fixed ordinate weight
\[
|\widehat\Phi(i\gamma_\chi)|^2,
\]
with conductor weight \(W(q/Q)/\varphi(q)\). The ordinate weight is not evaluated at gamma log Q. In their simplicity application, \(\widehat\Phi(ix)=(\sin x/x)^2\). Thus the weight has a fixed ordinate scale and tails; **1/log Q is the local spacing scale**, not the height range of the counted zeros. Xu’s Section 8.3 retains this weighting. [arxiv.org](https://arxiv.org/html/1211.6725v2?utm_source=chatgpt.com)

**Source checked.** CLLR, the definition of N_Phi(Q) and Theorem 1; Xu, Section 8.3.

**Proposed replacement.**

> Xu’s result averages over primitive characters with conductors in a dyadic range and uses a fixed weight in the ordinate, as in Chandee–Lee–Liu–Radziwiłł. The scale 1/log Q enters the normalized zero differences. It therefore concerns a different averaging and weighting regime from the sharp counts for one prime modulus considered here; neither result directly implies the other.

The conclusion about noncontainment remains appropriate after this correction.

### 6. Page 2, Remark 1.3: Kim’s ceiling should be attached explicitly to the stated optimization problem

**Classification: imprecision.**

**What is wrong.** “The route through the pair-correlation function on |alpha| <= 1” can sound like a ceiling for every conceivable argument using that information. Kim’s result bounds the specific unit-band linear-programming objective. His paper expressly distinguishes this from a limitation on all methods using pair correlation. The rounded ceiling \(0{,}6799036\) is safe; the issue is the breadth of the wording. [hexagonmath.org](https://hexagonmath.org/pdf/2612.00309v1?utm_source=chatgpt.com)

**Source checked.** Kim, Corollary A.2 and the discussion immediately following it.

**Proposed replacement.**

> The particular linear-programming bound [12, Proposition 2.1(b)], using the known pair-correlation information on |alpha| <= 1 and nonnegativity outside that interval, cannot yield a simple-zero proportion above 0,6799036, by Kim’s Corollary A.2.

This states exactly what is being compared without suggesting a universal barrier.

### 7. Page 2, Remark 1.3: Liu’s function class is incompletely stated

**Classification: imprecision.**

**What is wrong.** The draft says “f a fixed band-limited function”. The cited corollary assumes a **nonnegative band-limited Schwartz function**. Omitting Schwartz regularity leaves the weight class much broader than the cited statement, potentially even outside the convergence conditions for the sums.

**Source checked.** Liu, Corollary 2, printed p. 6, and its proof in Section 10. [hexagonmath.org](https://hexagonmath.org/pdf/2611.00509v1?utm_source=chatgpt.com)

**Proposed replacement.**

> Liu obtains 2/3 − o_f(1) under GRH for zeros weighted by |f(gamma)|^2, where f is a fixed nonnegative band-limited Schwartz function.

### 8. Pages 19–20, Section 7: the additional numerical checks are not reproducible from the cited location

**Classification: gap in reproducibility, not a gap in the analytic proof.**

**What is wrong.** A directory name such as `after-grh/` does not identify a publicly retrievable, fixed version of the checking materials. The supplied certificate is reproducible, but the claims about contour identities agreeing to 15 or 16 significant digits and zero lists being “certified complete by the argument principle” require different programs and records.

Numerical agreement and a rigorous completeness certificate are different claims. The latter needs an account of how winding numbers and numerical errors were controlled.

**Source checked.** Section 7 and the two supplied certificate files. I did not have the additional checking programs or their error bounds.

**Proposed replacement/addition.** Give an archival URL or DOI, a fixed revision, and commands for each reported check. For the completeness claim, identify the rigorous enclosure or other certification method. If the argument-principle calculation was ordinary numerical quadrature without a certified error bound, describe it as a numerical consistency check instead.

The candid statements that these checks are not formal verification or human review should remain.

### 9. Page 3, Section 2.1: restate the weight and admissibility conditions

**Classification: matter of style and exposition.**

**What is wrong.** The exact weight and the relation between its three parameters are central to both the long-polynomial estimates and the lower endpoint in T, but the reader must open [P1] to learn them. The missing-width issue in Finding 1 illustrates why these definitions should be visible here.

**Source checked.** [P1], Definition 2.2.

**Proposed addition.** Restate
\[
S=[-T_2,-T_1]\cup[T_1,T_2],\qquad
w=\mathbf1_S*G_\sigma,\qquad
\widetilde w(s)=w((s-\tfrac12)/i),
\]
\[
m(w)=\frac{T_2-T_1}{\pi},
\]
and
\[
\sigma\ge1,\qquad T_1\ge3\sigma\sqrt L,\qquad
2T_1\le T_2\le L^A.
\]
This is a small addition with substantial benefit for checking the proof.

## Task A: the local inequality

**The local inequality passes the substantive checks.**

For parity kappa, the archimedean contribution on the critical line is
\[
\ell_\kappa(\tfrac12+ir)
=
\log(q/\pi)+
\Re\frac{\Gamma'}{\Gamma}
 \left(\frac14+\frac\kappa2+\frac{ir}{2}\right).
\]
The arguments are therefore \(1/4+ir/2\) for even characters and \(3/4+ir/2\) for odd characters. Both are correctly handled.

Proposition 3.1 has the correct character conjugations. The completed nonprincipal Dirichlet L-function has no pole, so there is no missing contribution analogous to the two pole terms in the zeta explicit formula. The decay assumptions on h justify the contour movement and absolute convergence.

For the translated window, direct calculation gives
\[
\widehat h(x)=\frac{2\pi}{L}e^{-i\gamma x}k_\psi(x/L).
\]
Consequently the prime contribution is exactly
\[
-2\Re J(\rho,\chi).
\]
There is no missing factor of psi. The parity change affects the gamma term, not the normalization of the witness.

Theorem 3.2 also treats small ordinates properly. Replacing \(|\gamma|\) by \(\max(|\gamma|,4)\), and proving a separate estimate for \(|\gamma|<4\), avoids applying a large-height gamma approximation at the central point. The resulting bound is uniform in chi and includes all real gamma.

At a zero of multiplicity m, positivity gives the contribution \(m\Phi_\psi(0)=m\). Thus Corollary 3.3 has the correct direction:
\[
\Re J+a\le1-\frac m2+\eta(\gamma).
\]
For \(|\gamma|\le L^{A+1}\), its error is \(O(\log L/L)\). This is sufficient for the weighted certificate and is the appropriate adaptation of Xu’s local constraint. I checked the comparison with Xu’s Lemmas 3.1 and 4.1. [arxiv.org](https://arxiv.org/html/2611.34546v2?utm_source=chatgpt.com)

**The role of psi < 1 should be understood carefully.** It is needed for the family moment estimates: eventually \(Y=q^\psi<q/2\), the unwanted congruences are separated, and the principal-character subtraction is small relative to the family mass. It is not intrinsically required by this pole-free local explicit formula.

Lemma 3.4 correctly accommodates the Gaussian weight’s noncompact support. It removes the far tail from the multiple-zero indicator, then bounds that tail by the zero-counting estimate and Gaussian decay. It does **not** require an unavailable bound on the detector or witness at every far-away zero. The factor
\[
(1-\tau C_3\log L/L)^{-2}
\]
is used only after its denominator is positive.

## Task B: the witness moments

**Lemma 2.1 is correct, and Lemma 2.2 survives Finding 2 without a change to its conclusions.**

Writing eta = x − 1/2 gives
\[
\widetilde w(x+it)=w(t-i\eta),
\]
and hence
\[
\int_{\mathbb R}\widetilde w(x+it)e^{-i\xi t}\,dt
=
2\pi e^{(x-1/2)\xi-\sigma^2\xi^2/4}
 \widehat{\mathbf1_S}(\xi).
\]
The sign in the linear exponential is important and is correct. Its combination with \((\alpha/\beta)^c\) gives \((\alpha/\beta)^{1/2}\).

For the first moment, the logarithmic-derivative diagonal contributes
\[
-(q-1)m(w)\sum_n\frac{\Lambda(n)y_n}{n}.
\]
The factor q − 1 is correct at this intermediate stage: orthogonality is applied before the principal character is subtracted. Replacing it by q − 2 prematurely would obscure the calculation.

For the second moment, the gamma diagonal is
\[
(q-1)m_1(w)\sum_n\frac{y_n^2}{n}.
\]
Because both witness indices are below q/2, their equality modulo q forces actual equality, and the negative congruence cannot occur.

The extra logarithmic-derivative diagonals are precisely the prime-power-ratio cases
\[
m=p^\alpha,\qquad n=p^\beta,\qquad n'=p^{\alpha+\beta},
\quad \alpha,\beta\ge1.
\]
Their contribution is bounded using
\[
\frac{q\,m(w)}{L^2}
\sum_p(\log p)^3
 \sum_{\alpha,\beta\ge1}p^{-\alpha-\beta}
\ll \frac{qT_2}{L^2}.
\]
The prime sum converges. These terms therefore do not create an additional limiting variance.

The subtraction of the principal character is also accounted for. After division by
\[
N(w)\asymp q\,m(w)L,
\]
the displayed \(O(YT_2L)\) error is \(O(q^{\psi-1})\), uniformly over admissible triples. The extra second-moment correlation error is \(O(L^{-3})\). Both tend to zero.

Thus the limiting moments used in Section 6 are justified:
\[
\mathbb E_wJ\longrightarrow-\int_0^\psi uk_\psi(u)\,du,
\qquad
\mathbb E_w|J|^2\longrightarrow\int_0^\psi uk_\psi(u)^2\,du.
\]

## Task C: the long mixed moment and its main term

**The main term is the required one. The total length q^(theta + psi) exceeding q does not invalidate this calculation.**

Several details are particularly important.

First, Proposition 4.1 uses
\[
J(1-s,\bar\chi),
\]
which becomes \(\overline{J(\rho,\chi)}\) under H3. I checked the conjugations in the PDF, rather than relying solely on extracted text.

The even-character residue is also complete. The derivative in \(-F_\chi'(1)\) differentiates the witness \(J(1-s,\bar\chi)\), so the required witness-derivative term is present with the correct sign. There is no missing additional \(J'\) contribution.

Second, Lemma 4.2 removes proper prime powers at the appropriate scale. Their weighted second moment is
\[
\ll q\,m(w)/L,
\]
while the detector’s unnormalized squared norm is
\[
S_2(w)\ll q\,m(w)L^3.
\]
Cauchy–Schwarz therefore gives
\[
|S_J-S_{J_{\mathrm P}}|\ll q\,m(w)L,
\]
which is smaller than the mixed main term by a factor L. The extension to tapers with P(1) = 0 is legitimate.

Third, the right-line diagonal is
\[
d_R(u)=f(0)(1-2u)-f(u).
\]
Its nonzero value is not a contradiction with the organization of Xu’s original contour calculation. This paper uses [P1]’s transformed contour, placing the gamma-factor terms on a different side. The combined expression is what must agree.

Fourth, Lemma 4.4 correctly retains both ways in which the witness prime can occur:

- it does not divide the squarefree variable l and belongs to the remaining summation variable;
- it divides l and shortens the mollifier range to y/p.

The second case gives
\[
D_B(s;p)=-p^{-1}D^{(p)}_{\theta-u_p}(s).
\]
The Perron denominator remains \((\theta L)^j\). **The paper correctly does not replace it by \(((\theta-u_p)L)^j)\).** Such a replacement would change the taper and the main term.

The Euler-factor replacement in Lemma 4.6 is correct: restricting p from the mollifier variables leaves the full summation-variable factor at p. The resulting correction equals 1 at the expansion point, uniformly in p.

Lemma 4.7 handles the potentially delicate case y/p close to 1. On the shifted w-line, it uses only \(|Y_1^w|\le1\), without demanding a power saving in Y1. The derivative costs, Perron denominator and outer residue integral then give
\[
O(q^{1-v}L^{1-i}),
\]
uniformly as theta1 tends to zero.

Finally, the left-line density is
\[
d_L(u)=
\frac12f(0)(1-u)^2-(1-u)I_f-\frac12f(u)+I_f(u).
\]
Subtracting yields
\[
D_f(u)=
f(0)\left(\frac12-u-\frac12u^2\right)
+(1-u)I_f-\frac12f(u)-I_f(u).
\]
This agrees exactly with Xu’s degree-one density, equation (5.2). [arxiv.org](https://arxiv.org/html/2611.34546v2?utm_source=chatgpt.com)

The family normalization is
\[
(q-2)m(w)L^2
\]
for the unnormalized mixed sum, with \(L=\log q\). After centering,
\[
D_f(u)+uA_P
=
\frac{f(0)-f(u)}2+\int_0^u f
-\frac{f(0)}2(u+u^2),
\]
which is precisely the covariance functional used in the certificate. No additional leading conductor or parity factor remains.

## Task D: the remainders and the GRH hypotheses

**After correcting Proposition 5.1’s formulation, the remainders are uniformly negligible in the actual application.**

The central point is Lemma 5.2(a). Its transform argument gives a bound for the smoothed prime sum on Re s >= 1/2 + 2 epsilon that has no factor \(Y^{1/2}\). The extension of the kernel is continuous, its derivative has finite variation, and its transform supplies enough decay to shift the contour. The proper prime powers and the excluded primes dividing d are included in the estimates.

Lemma 5.3 then gives the required continuation and bound for the convolution series. In Proposition 5.4, summing over the short moduli does not reintroduce the length of the long witness. This is consistent with the GRH alternative described by Xu in Section 5.4. [arxiv.org](https://arxiv.org/html/2611.34546v2?utm_source=chatgpt.com)

Dividing by \(q\,m(w)L^2\), the relevant errors have the following sizes. The small exponent epsilon can be chosen after theta and psi are fixed.

| Contribution | Relative bound |
|---|---:|
| Right-line off-diagonal, j = 0 | Smaller than every fixed negative power of q |
| Right-line off-diagonal, j = 1, 2 | \(O(q^{-3(1-\psi)/2+\epsilon}/L)\) |
| Removed principal character on the right | \(O(q^{-(1-\psi)}L^5)\) |
| Shifted principal part on the left | \(O(q^{-(1-\psi)/2+4\epsilon}/(m(w)L^2))\) |
| Nonprincipal characters on the left | \(O(q^{\theta-1/2+2\epsilon}/(m(w)L^2))\) |
| Secondary term \(E'_J\) | \(O(q^{\theta-1}L^{3+A/2})\) |
| Removal and restoration of proper prime powers | \(O(1/L)\) |
| Gamma-factor and residue approximations | \(O(\log T_2/L+1/T_1+1/L)\) |

For example, after the exponent renamings used in the estimates, it is sufficient to choose
\[
0<\epsilon<
\min\left\{
\frac1{16},
\frac{1/2-\theta}{4},
\frac{1-\psi}{16}
\right\}.
\]
All the displayed powers of q then save a fixed positive exponent. Their remaining logarithmic factors are absorbed for sufficiently large q.

I would add one sentence to the proof of Theorem 5.6 making this choice explicit and stating that these terms are absorbed into its O(1/L) error. This is an explanatory improvement, not a new analytic input.

The uses of GRH fit the three listed forms:

- **H1:** the principal-character residue calculation and the associated zeta estimates.
- **H2:** the auxiliary nonprincipal character series, with primitive conductors at most \(y=q^\theta\).
- **H3:** positivity at the zeros, conjugation on the critical line, and the prime-power Cauchy–Schwarz reduction.

The occurrence of dq in a coefficient series in Proposition 5.4 does **not** require GRH for a character of conductor dq. The twisting character still has its original conductor K <= y. I found no additional GRH or Lindelöf assumption hidden here.

## Task E: the certificate and the deduction of Theorem 1.1

### The exact computation

I executed the supplied certificate.py using `python3 -I`. Its output is byte-for-byte identical to the supplied certificate.log.

The computed value is exactly
\[
\boxed{
c_2=
\frac{42\,877\,250\,366\,431\,111\,605\,585\,433\,888\,831}
     {60\,615\,489\,899\,628\,230\,622\,489\,900\,636\,273}
}
=
0{,}707364576899907\ldots.
\]

I checked the construction, not just the printed equality:

- the Legendre recurrence constructs the stated g8;
- the convolution integral has the correct overlap interval;
- the tapers are integrated from 1/2 and have the correct scaling at general theta;
- the covariance integral uses the correct separate formulas below and above theta;
- the matrices contain the centered covariances, followed by \(G=\Sigma+mm^{\mathsf T}\);
- the linear algebra is rational throughout. Floating-point conversion is used for display, not for the certificate decisions.

At the endpoint,
\[
A=(-3/8,-1/24,0,\ldots,0),
\]
and
\[
V_{jj}=\frac1{24(2j+1)}+\frac{\delta_{j0}}{48},
\qquad V_{ij}=0\quad(i\ne j).
\]
All twelve covariance entries agree with Table 1. The numerical data also agree with Xu’s Theorem 4.5 and Appendix A. [arxiv.org](https://arxiv.org/html/2611.34546v2?utm_source=chatgpt.com)

The decisive checks are:

| Quantity | Result |
|---|---:|
| \(A^{\mathsf T}V^{-1}A\) | \(19/8\) |
| Detectors-only proportion | \(19/27\) |
| gap | \(0{,}0167238988124844\ldots>0\) |
| \(D_J\) | \(0{,}00662435341981225\ldots>0\) |
| \(\beta^*_{13}\) | \(0{,}738789870455498\ldots>0\) |
| All LDL pivots of Sigma | Positive |
| Normal equations | \(G\beta^*=m\), exactly |

### The algebra and sign constraint

Lemma 6.3 is correct:
\[
\Delta=m^{\mathsf T}\Sigma^{-1}m,\qquad
G^{-1}m=\frac{\Sigma^{-1}m}{1+\Delta}.
\]
It follows that
\[
\kappa(\theta,\psi;\beta^*)
=m^{\mathsf T}G^{-1}m
=\frac{\Delta}{1+\Delta}.
\]
Block elimination gives
\[
\Delta=A^{\mathsf T}V^{-1}A+\frac{\mathrm{gap}^2}{D_J},
\qquad
\beta_n^*=\frac{\mathrm{gap}}{D_J(1+\Delta)}.
\]

The sign check is essential: the unconstrained optimum would not automatically be admissible for the local inequality. Here gap > 0 and \(D_J>0\), so the final coordinate is positive.

Corollary 6.1’s extension from normalized tapers to arbitrary tapers is valid. In particular, the argument for tapers vanishing at 1 uses a finite quadratic-polynomial identity and polarization; it does not interchange an uncontrolled limit with differentiation.

### The endpoints and uniformity

Lemma 6.4 provides exactly the continuity needed. The endpoint vector beta* stays fixed while theta and psi move into the admissible region. Its final coordinate therefore stays positive without any need to analyze a newly optimized vector.

For every eta > 0, choose fixed interior exponents with
\[
\kappa(\theta,\psi;\beta^*)>c_2-\eta.
\]
Then apply the uniform theorem at those fixed exponents. Taking the infimum over the allowed heights and then letting eta tend to zero proves a uniform \(c_2-o(1)\). No estimate uniform as theta approaches 1/2 or psi approaches 1 is required. No explicit rate for the endpoint constant is established or claimed.

### The lower height and multiplicity convention

Theorem 6.5’s choice
\[
T_1=T/\omega,\qquad
\sigma=\frac{T_1}{3\sqrt L},
\qquad
2\le\omega\le L^{\epsilon_0}/3
\]
is admissible down to \(T=L^{1/2+\epsilon_0}\), because
\[
\sigma\ge1,\qquad 2T_1\le T.
\]
The central loss is O(1/omega), and the exterior tail relative to the main count is
\[
O\!\left(\frac1{\omega\sqrt L}\right).
\]
Thus there is no hidden stronger lower bound on T.

The counting convention also survives unchanged. Equivalently, the probability measure puts mass \(m_\rho w(\gamma)\) at each distinct pair \((\chi,\rho)\). A multiple zero contributes all of its multiplicity to the complementary indicator; a simple zero contributes once to the simple-zero indicator. Zeros belonging to different characters remain separate pairs.

The sharp-count argument subtracts the tail of **all** zeros counted with multiplicity, which dominates the simple-zero tail in the required direction. Consequently, the deduction gives the denominator stated in Theorem 1.1, not a distinct-zero denominator.

## Task F: context, attribution and production account

After Findings 5–7, the comparison is substantially fair.

I found no prior result in the sources inspected that supplies this particular theorem for one prime modulus, with sharp counts through the stated growing-height range and this constant. That is a limited literature-search conclusion, not an exhaustive priority certification.

The novelty should remain attached to the **family mixed-moment evaluation and its uniform application**. The local multiplicity principle and the finite-dimensional certificate are inherited ingredients. The draft generally makes that distinction.

The Knausgård attribution is fair at the level stated. His subsequent paper expressly describes his earlier work as independently combining the pointwise multiplicity bound with the mollified derivative. An author submission dated 24 November also records that coupling. Neither source supplies the fixed-prime-modulus theorem here. [alphaxiv.org](https://www.alphaxiv.org/abs/2611.riemann-zeta-distinct-zeros.pdf?utm_source=chatgpt.com) I would add a stable URL and a pinpoint reference to bibliography entry [6]; I could not retrieve the full earlier paper itself.

The Hua–Yang comparison and the short-paper comparison require a qualification in this report: I could corroborate their quoted constants and ranges from indexed material, but could not inspect the specified versions’ theorem statements directly. I therefore cannot mark those two source checks complete.

**Corollary 1.2 has the correct logical relationship to the cited external GRH theorem.** Sutherland’s verification record explicitly states `LFunction_eq_zero_re` for all positive moduli and all Dirichlet characters, and reports statement comparison and independent checking. This covers the Dirichlet hypothesis needed here, including the modulus-one case. I checked that record and the stated theorem; I did not rerun the Lean development. [math.mit.edu](https://math.mit.edu/~drew/grh/?utm_source=chatgpt.com)

Section 7 is candid about the production process and does not present agreement between model instances as independent verification. For a journal version, I would:

- retain a concise disclosure of AI assistance, responsibility, and the limits of checking;
- move the detailed history of model instances, repairs and literature-search counts to supplementary material;
- add the reproducibility information requested in Finding 8;
- restate the weight definitions and the precise moment input from [P1] in the present paper;
- keep the distinction between the formal verification of the external GRH theorem and the ordinary written proof of this paper’s new analytic argument.

The number of checking runs is not evidence that an asymptotic estimate is correct. The exact certificate is useful because its mathematical inputs and arithmetic can be inspected and reproduced.

## Verdict

**Favorable on the new transfer after the stated corrections, with acceptance dependent on scrutiny of the imported results from [P1].** I found no structural defect forcing a reduction of c2 or a higher lower endpoint for T. The certificate is correct, the mixed main term matches the required density, and the deduction preserves counting with multiplicity. I would request revision rather than accept the draft unchanged.

### What I did not check

- A complete independent proof audit of every result in [P1], especially its full mollified second-moment theorem and numerical kernel constants. I checked the interfaces and relevant supporting arguments used here.
- A build or kernel replay of the GRH Lean development.
- The auxiliary small-q numerical checks reported in Section 7, or their claimed zero-list completeness certificates.
- Hua–Yang v2, Theorem 2.1, and the short paper’s v3, Corollary 1.2, from their primary full texts; retrieval was unsuccessful.
- The full earlier Knausgård paper, Xu’s higher-order certificates, or the proofs of all contextual comparison results.
- An exhaustive novelty search through MathSciNet, zbMATH, or all unpublished work.