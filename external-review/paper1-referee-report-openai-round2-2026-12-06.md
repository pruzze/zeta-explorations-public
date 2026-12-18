<!-- Verbatim copy of the round-2 review of paper 1 as pasted by Fredrik in the chat (OpenAI ChatGPT), 6 December 2026. Not edited. -->

# **Second-round referee report**

**Manuscript:** *Simple zeros of Dirichlet L-functions to a prime modulus at polylogarithmic height: the Conrey–Ghosh–Gonek bound*

**Version:** Revised draft, 6 December 2026\
**Review scope:** Tasks A–D of the accompanying reviewer memo.

## **1. Executive assessment**

The revised manuscript is substantially stronger than the version submitted for round 1. In particular, the three principal repairs address the mathematical objections raised in that review, and I find no reason to change the proposed constant \\(19/27\\) as a consequence of those repairs.

I also confirm that the original objection to Lemma 4.6 arose from a misreading of the typeset fractions. The author's decision not to change the underlying mathematical argument was justified. I withdraw that round-1 objection.

| Item                                 | Round-2 assessment                                                  |
| ------------------------------------ | ------------------------------------------------------------------- |
| Lemma 4.15: omitted residue          | Correct repair; further justification of contour limits recommended |
| Lemma 4.6: three-circles argument    | Original argument correct                                           |
| Lemma 5.5(a): cancellation           | Correct repair                                                      |
| Theorem 5.6: missing Euler factor    | Correct alternative repair                                          |
| Theorem 5.6: holomorphic remainder   | Correct                                                             |
| Lemma 6.6: optimisation              | Correct                                                             |
| Theorems 1.1 and 6.7: GRH hypotheses | Correct logical structure                                           |
| Corollary 1.2: removal of GRH        | Supported by the published Lean verification record                 |
| CGG constants                        | Agree with the classical formulas                                   |

The remaining points concern the precision and completeness of certain estimates, the exact scope of some statements, and additional local issues identified below.

The appropriate distinction is between validating the principal repairs and certifying the entire 26-page argument. This report does the former and provides a further mathematical audit of the latter, but is not a formal verification or a substitute for specialist human refereeing.

All manuscript page references below refer to `cgg-family-revised.pdf`. I have also compared the revised passages with the previous PDF and the supplied LaTeX diff.&#x20;

cgg-family-revised.pdf

reviewed-to-revised.diff.txt



## **2. Task A — Lemma 4.15 and Theorem 4.17**

### **2.1. The revised contour argument**

**Assessment: the repair is mathematically correct.**

For clarity, write

\\[ a=\frac1{20},\qquad x=s-1, \\]

and consider an individual summand in (4.8), with integrand

\\[ \frac{y^{w+w'}Z^{(2)}A^{(2)}} {w^{j+1}(w')^{i'+1}}. \\]

The three differentiation variables are handled by Cauchy integration, as in the revised proof.

The relevant meromorphic factor is

\\[ Z^{(2)} = \frac{ \zeta(s+\alpha)\zeta(s+\beta)\zeta(s+\gamma) \zeta(1+w-x)\zeta(1+w)\zeta(1+w+w') }{ \zeta(s)\zeta(s+w') \zeta(1+w+\alpha)\zeta(1+w+\beta) \zeta(1+w+\gamma) }. \\]

I checked the following contour movements separately.

| Contour movement                                              | Poles crossed           |
| ------------------------------------------------------------- | ----------------------- |
| Move \\(w'\\) from \\(1\\) to \\(-a\\), keeping \\(\Re w=1\\) | \\(w'=0\\)              |
| Move \\(w\\) in the \\(w'=0\\) residue                        | \\(w=0,\ w=x\\)         |
| Move \\(w\\) in the remaining double integral                 | \\(w=0,\ w=x,\ w=-w'\\) |

There are no additional poles from reciprocal zeta factors, since their arguments remain strictly to the right of the critical line.

The poles of \\(\zeta(s+\alpha)\\), and similarly those involving \\(\beta,\gamma\\), remain outside the differentiation circles.

The revised construction of the nested small contours is therefore correct. In particular, the pole \\(w'=-w\\) is outside the \\(w'\\)-circle whenever \\(w\\) is on the prescribed \\(w\\)-circle.

This is precisely the separation missing from the original argument.&#x20;

cgg-family-revised.pdf



### **2.2. Analyticity of the Euler product&#x20;**\\(A^{(2)}\\)

**Assessment: Proposition 4.14 supplies the required analyticity and uniform boundedness.**

I checked the local factor expansion rather than simply assuming the proposition.

Write

\\[ \delta=w-x,\qquad f_p(s)=1+B_p+O(p^{-8/5}), \\]

where

\\[ B_p=p^{-s-\alpha}+p^{-s-\beta} +p^{-s-\gamma}-p^{-s}-p^{-s-w'}. \\]

On the region \\(\mathcal R\\) of Proposition 4.14, every exponent occurring in \\(B_p\\) has real part at least \\(4/5\\). Also,

\\[ |p^{-\delta}|\le p^{1/5}. \\]

Consequently,

\\[ E_p = 1+B_p-p^{-\delta}B_p +p^{-1-\delta}+O(p^{-7/5}). \\]

The first-order terms are exactly those obtained from the local Euler factor of \\(Z^{(2)}\\).

The smallest real part of an exponent among those first-order terms is \\(3/5\\). Products of two such terms therefore contribute \\(O(p^{-6/5})\\), giving

\\[ A_p=1+O(p^{-6/5}). \\]

This establishes normal convergence of the Euler product in the required region, with sufficient margin for holomorphic continuation to a neighbourhood of the contours.

The exceptional factor at \\(p=q\\) is harmless. In fact, at the central point, for either value of \\(\nu\\),

\\[ A_q=1-\frac1q+\frac1{q^2}. \\]

Thus the stated estimate \\(A^{(\nu)}=1+O(q^{-4/5})\\) at that point is more than sufficient.

The contours used in Lemma 4.15 all remain inside the region of Proposition 4.14. For example, on the most demanding shifted lines,

\\[ \Re(x-w)\le \frac1{4L}+\frac1{20} <\frac15 \\]

when \\(L\ge40\\).

**Conclusion:** I find no analyticity obstruction in the Euler product used for the repair.&#x20;

cgg-family-revised.pdf



### **2.3. The residue at&#x20;**\\(w=-w'\\)

**Assessment: the claimed bound&#x20;**\\(O\_{\theta,P}(qL^{2-i})\\)**&#x20;is correct.**

At \\(w=-w'\\), the factor \\(y^{w+w'}\\) is identically one. After taking the residue of \\(\zeta(1+w+w')\\), the zeta quotient becomes

\\[ \frac{ \zeta(s+\alpha)\zeta(s+\beta)\zeta(s+\gamma) }{ \zeta(s) } \cdot \frac{ \zeta(1-w'-x)\zeta(1-w') }{ \zeta(s+w') \prod\_{\eta=\alpha,\beta,\gamma} \zeta(1-w'+\eta) }. \\]

The two numerator factors in the second quotient are absolutely bounded, because their arguments have real parts exceeding one by a fixed positive amount.

The three reciprocal zeta factors involving \\(1-w'+\eta\\) are also bounded by absolute convergence. The remaining reciprocal factor, \\(1/\zeta(s+w')\\), is bounded under RH by a small power of \\(1+|\Im w'|\\).

On the \\(x,\alpha,\beta,\gamma\\) circles, the first quotient has size \\(O(L^2)\\): the three numerator factors each contribute \\(O(L)\\), while \\(1/\zeta(s)=O(L^{-1})\\).

The complete logarithmic power count is as follows.

| Factor                       | Contribution                  |
| ---------------------------- | ----------------------------- |
| \\(q^s\\)                    | \\(O(q)\\)                    |
| Local zeta quotient          | \\(O(L^2)\\)                  |
| Three Cauchy derivatives     | \\(O(L^3)\\)                  |
| \\(x^i\\)                    | \\(O(L^{-i})\\)               |
| Length of the \\(x\\)-circle | \\(O(L^{-1})\\)               |
| Two mollifier normalisations | \\(O\_{\theta,P}(L^{-2})\\)   |
| Remaining vertical integral  | \\(O_P(1)\\)                  |
| **Total**                    | \\(O\_{\theta,P}(qL^{2-i})\\) |

The remaining integral is absolutely convergent since \\(i',j\ge1\\):

\\[ \int\_{\mathbb R} \frac{(1+|v|)^{1/10}} {|{-a+iv}|^{i'+j+2}}\\,dv <\infty. \\]

The residue is consequently one logarithmic order smaller than the principal term \\(qL^{3-i}\\).

This repair preserves the coefficient \\(Q_2^{(i)}(\theta,P)\\). There is no additional leading term from the diagonal pole.&#x20;

cgg-family-revised.pdf



### **2.4. Finding 1 — Explicit justification of the horizontal limits**

Gap — minor and repairable

**Location:** Page 16, Lemma 4.15, the contour movements following (4.8).

The revised proof identifies the correct poles and obtains the correct power savings. It nevertheless compresses the justification for the infinite contour movements into an appeal to convexity and Lemma 4.11.

For a proof whose principal novelty is the evaluation of this moment, I recommend explicitly recording the integrability estimates.

Write \\(u=\Im w\\), \\(v=\Im w'\\). Away from the specified poles, RH and Lemma 4.11 imply a bound of the form

\\[ |Z^{(2)}A^{(2)}| \ll\_{\eta,P} L^C (1+|u|)^\eta (1+|v|)^\eta (1+|u+v|)^\eta, \\]

for every sufficiently small fixed \\(\eta>0\\), after choosing the exponent in the individual zeta estimates sufficiently small.

Using

\\[ 1+|u+v|\le(1+|u|)(1+|v|), \\]

the vertical integrands are bounded by a constant times

\\[ L^C (1+|u|)^{-j-1+2\eta} (1+|v|)^{-i'-1+2\eta}. \\]

For \\(i',j\ge1\\), these bounds are integrable when \\(\eta\\) is sufficiently small.

The horizontal sides can be treated by fixing the other integration variable, performing the one-variable contour shift, and then using absolute convergence to integrate the resulting identity. This avoids any ambiguity about a simultaneous truncation near the moving pole \\(w=-w'\\).

On the residue at \\(w'=0\\), the same estimates apply to the \\(w'\\)-derivatives of the zeta factors, or alternatively one can represent that residue by the small \\(w'\\)-circle.

**Source checked:** Proposition 4.14, Lemma 4.11 and the revised proof of Lemma 4.15. I also checked CGG, p. 509, and Bui–Heath-Brown, p. 3, for the underlying RH-based contour-shift method.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://www.sas.rochester.edu\&sz=32)

SAS Rochester+1



**Proposed addition:**

> All contour shifts are first carried out with the other integration variable fixed. On the shifted vertical lines, and away from the listed poles, Lemma 4.11 and Proposition 4.14 bound the integrands by \\(L^C\\) times arbitrarily small powers of \\(1+|\Im w|\\), \\(1+|\Im w'|\\), and \\(1+|\Im(w+w')|\\), multiplied by \\(w^{-j-1}(w')^{-i'-1}\\). Since \\(j,i'\ge1\\), the horizontal integrals tend to zero and the resulting vertical integrals converge absolutely. Fubini's theorem therefore permits the successive contour movements.

No new analytic theorem is required for this addition.

### **2.5. Finding 2 — The error-term sentence inadvertently includes the main term**

Imprecision

**Location:** Page 16, Lemma 4.15.

The revised proof states:

> Every resulting term except the last has \\(|y^{w+w'}|\ll y^{-1/20}\\) ...

Read literally, this includes the retained small-circle integral, which does not satisfy this bound. Its exponential factor is of order one.

The intended meaning is evident, and the subsequent calculation is correct.

**Source checked:** Revised contour decomposition and corresponding LaTeX diff.&#x20;

reviewed-to-revised.diff.txt



**Proposed replacement:**

> Apart from the retained small-circle integral and the residue at \\(w=-w'\\), every resulting term has \\(|y^{w+w'}|\ll y^{-1/20}\\) and contributes \\(O(qy^{-1/20}L^C)\\) to the \\(x\\)-residue.

### **2.6. Does Theorem 4.17 follow?**

Yes, with the contour justification above made explicit.

The expansion

\\[ \widehat W^{(i)}(1)/i! \ll m(w)(\log T_2)^i \\]

combined with Lemma 4.15 gives, for \\(i\ge1\\),

\\[ qL^{\nu+1-i}m(w)(\log T_2)^i. \\]

Relative to the leading term \\(qm(w)L^{\nu+1}\\), this is

\\[ O\left(\left(\frac{\log T_2}{L}\right)^i\right). \\]

Only finitely many derivatives occur because the pole order is at most five. Since \\(T_2\le L^A\\), the total contribution of the higher derivatives is within the stated relative error \\(O(\log T_2/L)\\).

The error from the new diagonal residue is also within that estimate.

Furthermore, I checked Proposition 4.16 against Bui–Heath-Brown, equations (7) and (8), and against the calculation at the end of CGG, p. 521. Both coefficients agree exactly:

\\[ Q_1=\frac12-\theta\int_0^1P, \\]

\\[ \begin{aligned} Q_2={}&\frac1{12} -\frac{\theta}{2}\int_0^1P +\frac{3\theta}{2}\int_0^1P^2\\\ &-\frac{\theta^2}{2} \left(\int_0^1P\right)^2 -\frac1{24\theta}\int_0^1(P')^2. \end{aligned} \\]

This is an important independent consistency check on the new Euler-product calculation.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://arxiv.org\&sz=32)

arXiv+1



**Verdict on Task A:** Accepted, subject to the two local improvements above.

## **3. Task B — Lemma 5.5(a) and Theorem 5.6**

### **3.1. Lemma 5.5(a): the small-contour residue**

**Assessment: the revised cancellation proof is correct.**

Put \\(r=1/\log y\\). The residue at \\(z=-w\\) is

\\[ R(w)= (\xi-w)(\eta+w) \mathcal B(\xi,\eta,-w,w) \widehat P(-w)\widehat P(w). \\]

When \\(\mathcal B\\) is replaced by one,

\\[ \widehat P(-w)\widehat P(w) \\]

is a finite Laurent polynomial involving only powers \\(w^{-n}\\) with \\(n\ge4\\).

The factor

\\[ (\xi-w)(\eta+w) \\]

has degree two in \\(w\\). Hence their product involves only powers \\(w^{-n}\\) with \\(n\ge2\\).

There is no \\(w^{-1}\\) coefficient, so the residue of the leading model vanishes identically.

For the remaining contribution, uniformly on \\(|w|=r\\),

\\[ \mathcal B-1=O(r),\qquad (\xi-w)(\eta+w)=O(r^2), \\]

and

\\[ \widehat P(\pm w)=O(r^{-1}). \\]

The integrand of the remaining residue is therefore \\(O(r)\\), and the contour length is \\(O(r)\\). Thus

\\[ \operatorname{Res}\_{w=0}R(w)=O(r^2). \\]

The claimed estimate follows:

\\[ \boxed{ O((\log y)^{-2}). } \\]

Replacing \\(\mathcal B\\) by one in the two-dimensional small-circle integral gives the same error: the model integrand has size \\(O(r^{-1})\\), the replacement introduces a factor \\(O(r)\\), and the two-dimensional contour measure has size \\(O(r^2)\\).

I find no defect in the repaired argument.&#x20;

cgg-family-revised.pdf



### **3.2. Theorem 5.6: restoring the terms with&#x20;**\\(q\mid l\\)

**Assessment: the revised argument is a correct alternative to introducing&#x20;**\\(\zeta_q\\)**.**

After imposing \\(mh=nk\\), write

\\[ m=k'l,\qquad n=h'l, \\]

where \\(h'\\) and \\(k'\\) are coprime and both smaller than \\(q\\).

The terms omitted by character orthogonality are exactly those with \\(q\mid l\\). Set \\(l=ql_1\\). Then

\\[ \frac{mn}{q}=qh'k'l_1^2\ge ql_1^2. \\]

By the kernel decay in Lemma 5.2,

\\[ |\mathcal V\_\kappa(mn/q)| \ll(1+l_1^2/2)^{-3} \\]

uniformly for \\(|t|\le q\\).

For the shifted powers, we have

\\[ (mn)^{C_0/L} =(q^2h'k'l_1^2)^{C_0/L} \ll\_{C_0}l_1^{2C_0/L}. \\]

If \\(L\ge4C_0\\), this gives

\\[ |m^{-s_1}n^{-s_2}| \ll\_{C_0}q^{-1}l_1^{-1/2}. \\]

Consequently the restored terms contribute at most

\\[ \frac{C\_{C_0,P}}q \sum\_{h,k\le y}(hk)^{-1/2} \sum\_{l_1\ge1} l_1^{-1/2}(1+l_1^2/2)^{-3}. \\]

The final sum converges, while

\\[ \sum\_{h,k\le y}(hk)^{-1/2}\ll y. \\]

The total is \\(O\_{C_0,P}(y/q)\\) before multiplication by \\((q-1)/2\\), and hence \\(O\_{C_0,P}(y)\\) afterwards.

This is strictly smaller than the existing off-diagonal error bound.

The same reasoning applies to the dual approximate-functional-equation sum because its shifts satisfy the same bounds and \\(\mathcal X\_\kappa\ll\_{C_0}1\\).

Therefore the error term of Theorem 5.6 remains unchanged:

\\[ O\_{\varepsilon,C_0,P} \left( yq^{1/2+\varepsilon}(1+|t|)^{1/2+\varepsilon} +q^{3/4+\varepsilon} \right). \\]

The alternative repair is valid. In fact, it is convenient here because it preserves the simpler expressions involving the ordinary zeta function.&#x20;

cgg-family-revised.pdf



### **3.3. Holomorphy across&#x20;**\\(\alpha+\beta=0\\)

**Assessment: correct.**

The two extra residues arising from the poles of the zeta factors cancel exactly, not merely asymptotically.

On the hyperplane \\(\beta=-\alpha\\), there is also a direct way to see the removable singularity. One has

\\[ \mathcal X\_\kappa(\alpha,-\alpha,t)=1, \\]

and the two occurrences of \\(S\\) become identical:

\\[ S(\beta,\alpha)=S(-\alpha,-\beta). \\]

The opposite residues of

\\[ \zeta(1+\alpha+\beta),\qquad \zeta(1-\alpha-\beta) \\]

therefore cancel.

The two shifted integrals have holomorphic integrands with locally uniform integrable majorants. The extended main term is holomorphic, and so is

\\[ \Phi\_\kappa-\frac{q-1}{2}\mathcal M\_\kappa. \\]

The uniform error estimate extends to the hyperplane by continuity.

Differentiation of this remainder by Cauchy's formula, with a cost of \\(O(L^2)\\) for the mixed derivative, is consequently justified. This establishes the required input to Theorem 5.9.

### **3.4. Finding 3 — Missing large-**\\(q\\)**&#x20;qualification**

Error — statement as literally quantified

**Location:** Page 20, Theorem 5.6.

The theorem is stated uniformly for prime \\(q\\) and

\\[ |\alpha|,|\beta|\le C_0/L, \\]

whereas Proposition 5.1 and Lemma 5.2 impose the shift domain

\\[ |\alpha|,|\beta|\le1/8. \\]

The proof of Theorem 5.6 also introduces the condition \\(L\ge4C_0\\), which is not present in the theorem statement.

For fixed \\(C_0\\), these conditions are automatic for sufficiently large \\(q\\). But the theorem should not literally be stated for arbitrary prime \\(q\\). At small \\(q\\), its shift domain can even contain gamma-factor poles.

**Source checked:** Definitions preceding Proposition 5.1, Lemma 5.2 and Theorem 5.6.&#x20;

cgg-family-revised.pdf

cgg-family-revised.pdf



**Proposed replacement:**

> Assume the Riemann hypothesis and fix \\(C_0\ge1\\). Uniformly for sufficiently large prime \\(q\\), with the threshold allowed to depend on \\(C_0\\), ...

Alternatively, impose \\(L\ge8C_0\\), together with any fixed lower threshold required for the auxiliary asymptotic estimates.

This has no effect on Theorem 1.1.

**Verdict on Task B:** Both substantive repairs are accepted. The missing large-\\(q\\) qualification is a separate, local statement issue.

## **4. Task C — Other revisions**

### **4.1. Lemma 4.6: withdrawal of the round-1 objection**

**Assessment: the original proof was correct.**

I checked the actual fractions in the LaTeX diff:

\\[ s_0=1+\varepsilon/2+it, \\]

\\[ r\_{\mathrm{in}}=\varepsilon/4,\qquad r\_{\mathrm{out}}=1/2. \\]

The leftmost points of these circles have real parts

\\[ 1+\varepsilon/4 \\]

and

\\[ 1/2+\varepsilon/2, \\]

respectively.

Thus the inner circle lies entirely in the region of absolute convergence, and the outer circle lies inside the region on which the Borel–Carathéodory estimate was established.

In fact, taking \\(\delta=\varepsilon/4\\), the outer circle is contained in the disc about \\(2+it\\) of radius

\\[ 3/2-\varepsilon/2, \\]

since the distance between the centres is \\(1-\varepsilon/2\\).

For a point with

\\[ 1/2+\varepsilon\le\sigma\le1+\varepsilon/4, \\]

its distance from the centre of the three-circles construction is

\\[ r_2=1+\varepsilon/2-\sigma \le(1-\varepsilon)/2. \\]

Hadamard's three-circles theorem gives an exponent of \\(\log X\\) at most \\(1-\eta(\varepsilon)\\), where

\\[ \eta(\varepsilon) = \frac{\log(1/(1-\varepsilon))} {\log(2/\varepsilon)} >0. \\]

This is exactly the exponent printed in the manuscript.

The ensuing inequality

\\[ C\_\varepsilon(\log X)^{1-\eta} \le\varepsilon\log X+O\_\varepsilon(1) \\]

establishes both the upper and reciprocal bounds for \\(L(s,\psi)\\). Cauchy's formula then gives the derivative estimates.

**No mathematical correction is required.** Writing the fractions with slashes was a sensible editorial change, but the original geometric argument was already sound. The mistake in round 1 was mine.&#x20;

reviewed-to-revised.diff.txt



### **4.2. Lemma 6.6: optimisation of the mollifier**

**Assessment: correct.**

I independently recomputed the optimisation.

Let

\\[ I=\int_0^1P(x)\\,dx,\qquad J=\int_0^1P'(x)^2\\,dx. \\]

Then

\\[ \lambda= \left(\frac12+\theta I\right)^2 +\frac1{12}+\frac{J}{12\theta}. \\]

For fixed \\(I\\), the minimiser of \\(J\\) subject to the endpoint constraints is

\\[ P_c(x)=-cx^2+(1+c)x, \qquad c=6(I-1/2). \\]

Indeed, writing \\(P=P_c+Q\\), integration by parts gives

\\[ \int_0^1P_c'Q'=0, \\]

and hence

\\[ J=1+\frac{c^2}{3}+\int_0^1(Q')^2. \\]

It remains to optimise

\\[ \frac{(a_0+a_1c)^2}{d_0+d_2c^2}, \\]

with the coefficients given in the revised proof.

Cauchy's inequality gives the sharp upper bound

\\[ \frac{a_0^2}{d_0}+\frac{a_1^2}{d_2} =3\theta(1+\theta)+\theta^3 =(1+\theta)^3-1, \\]

with equality precisely at \\(c=\theta\\).

It follows that

\\[ \boxed{ C_s(\theta,P\_\theta)=1-(1+\theta)^{-3}. } \\]

At \\(\theta=1/2\\),

\\[ P\_{1/2}(x)=\frac32x-\frac12x^2, \\]

\\[ I=\frac7{12},\qquad J=\frac{13}{12}, \\]

and

\\[ \lambda=\frac{57}{64},\qquad C_s=\frac{19}{27}. \\]

The new proof is shorter and more robust than the previous branch-by-branch optimisation. It also makes clear that the result does not require the numerator's linear expression to be positive for every admissible polynomial.

### **Optimised simple-zero lower bound**

The endpoint θ = 1/2 is reached as a limit of the admissible mollifier lengths, not by inserting θ = 1/2 into the moment estimates.

The deduction of Theorem 1.1 by taking fixed \\(\theta\\) arbitrarily close to \\(1/2\\) is legitimate. No uniformity of the moment estimates as \\(\theta\to1/2\\) is needed.

### **4.3. Theorems 1.1 and 6.7, and Corollary 1.2**

**Assessment: the revised logical structure is correct.**

The analytic argument uses the following three inputs.

| GRH input                                                                      | Purpose                                                   |
| ------------------------------------------------------------------------------ | --------------------------------------------------------- |
| GRH for non-principal characters modulo \\(q\\)                                | Positivity and Cauchy–Schwarz in Lemma 6.4                |
| GRH for primitive non-principal characters of conductor at most \\(q^\theta\\) | Bounds for the non-principal discrete sums in Section 4.4 |
| RH for \\(\zeta\\)                                                             | Principal discrete sums and continuous mollified moments  |

I find no further use of GRH in the proof. In particular, the contour identities of Section 2, the kernel analysis of Section 3, and the approximate functional equation are independent of it.

The separation between the conditional analytic theorem and the corollary invoking the formal proof is therefore appropriate.

I also independently accessed Andrew Sutherland's verification record, updated 27 November 2026. It includes the exact statements of the five checked theorems, among them:

- `LFunction_eq_zero_re`
- `LFunction_eq_zero_re_of_isPrimitive`
- `LFunction_ne_zero_of_half_lt_re`

The primitive-character theorem directly matches the definition of GRH used in Theorem 1.1. The non-vanishing theorem directly supplies the zero-free half-plane required in Section 4.4.

The verification record reports that the statements were compared against Mathlib-only challenge files, that the proofs depend only on the three standard Lean axioms, and that independent proof checkers accepted the exported proof. The joint Lean FRO and Mathlib Initiative statement of 21 November 2026 provides additional confirmation.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://math.mit.edu\&sz=32)

math.mit.edu+2



Subject to the correctness of the analytic argument in this manuscript, Corollary 1.2 is consequently supported by the cited external theorem. I do not regard its unconditional status as an unsupported assertion about the existence of a GRH proof.

### **4.4. Finding 4 — Slightly improve the exact formulation of the GRH inputs**

Imprecision

**Location:** Pages 1–2 and 23, Section 1 and Theorem 6.2; page 25, Section 7.

The primitive character of conductor one is already included separately through RH for \\(\zeta\\). Statements asserting non-vanishing for every primitive character of conductor at most \\(q^\theta\\) on the entire half-plane \\(\Re s>1/2\\) should account for the pole of \\(\zeta\\) at \\(s=1\\).

Although the intended meromorphic interpretation is evident, a more precise description is available.

**Source checked:** The three GRH applications, and Sutherland's exact statement of `LFunction_ne_zero_of_half_lt_re`, which explicitly excludes the principal-character pole.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://math.mit.edu\&sz=32)

math.mit.edu



**Proposed replacement:**

> For primitive non-principal characters \\(\psi\\) of conductor \\(K\\), \\(1\<K\le q^\theta\\), we use the non-vanishing of \\(L(s,\psi)\\) on \\(\Re s>1/2\\); the conductor-one case is handled separately by the Riemann hypothesis for \\(\zeta\\).

For Corollary 1.2, citing `LFunction_eq_zero_re_of_isPrimitive` directly would also give an exact match to the paper's stated GRH hypothesis.

These are editorial improvements, not additional mathematical assumptions.

### **4.5. Section 1: the height range of Theorem 5.6**

The revised distinction between an additive estimate for \\(|t|\le q\\) and an asymptotic range is necessary and correct.

Fix a positive margin \\(\delta\\), and suppose

\\[ |t|\le q^{1-2\theta-\delta}. \\]

Choose the error exponent \\(\varepsilon\\) sufficiently small relative to \\(\delta\\). Then

\\[ yq^{1/2+\varepsilon}(1+|t|)^{1/2+\varepsilon} \ll q^{1-\delta/2+2\varepsilon}. \\]

This is \\(o(q)\\). The second error is also \\(o(q)\\).

After mixed differentiation, the error is \\(o(qL^2)\\), as required for the mollified derivative moment.

### **4.6. Finding 5 — Distinguish the unshifted moments from arbitrary complex shifts**

Imprecision

**Location:** Page 2, the third distinguishing feature of the argument; page 3, Remark 1.3(d).

For a general shifted main term \\(\mathcal M\_\kappa(\alpha,\beta,t)\\), it is not appropriate to claim a relative asymptotic uniformly without establishing that the main term is bounded away from zero.

This is not a problem for the application at \\(\alpha=\beta=0\\), where the relevant leading constants are positive.

For the wider polynomial-height range, a convenient way to make that positivity explicit is to introduce the effective mollifier parameter

\\[ \theta_t=\frac{\log y}{\ell\_\kappa(1/2+it)}. \\]

By Lemma 5.2(d), this remains in a fixed compact subset of \\((0,\infty)\\) for fixed \\(\theta\\) and \\(|t|\le q\\), as \\(q\to\infty\\).

The same local expansion used in Lemma 5.7, now scaled by \\(\ell\_\kappa\\) rather than by \\(L\\), gives positive leading constants for the unshifted moments.

**Source checked:** Theorems 5.6 and 5.9, Lemmas 5.2 and 5.7.

**Proposed replacement:**

> The shifted mollified second moment is evaluated with a uniform additive error for \\(|t|\le q\\). For every fixed \\(\delta>0\\), this error is \\(o(q)\\) in the range \\(|t|\le q^{1-2\theta-\delta}\\), and its mixed derivative at zero is \\(o(qL^2)\\).

This states precisely what the theorem supplies, without making an unnecessary assertion concerning the relative size of a possibly vanishing shifted main term.

## **5. Verification of the revised literature discussion**

I checked the cited external sources directly, rather than relying on the descriptions in the reviewer memo.

| Citation                       | Result of verification                                                                |
| ------------------------------ | ------------------------------------------------------------------------------------- |
| CGG (1998)                     | Correct attribution of \\(19/27\\) under RH and GLH                                   |
| Bui–Heath-Brown (2013)         | Correct attribution of the removal of GLH                                             |
| Liu, Theorem 4 and Corollary 5 | Correct description of the additional prime-pair conjecture and the \\(11/12\\) bound |
| Dickinson, Corollary 1.1       | Correct: \\(0,382\\) for simple zeros on the critical line                            |
| Dickinson, Theorems 1.2–1.3    | Correct mollifier exponents                                                           |
| Xu, Theorem 1                  | Correct: \\(0,7127406684\\)                                                           |
| Xu, Proposition 3              | Correct: \\(0,93508\\) is a conservative truncation of the reported bound             |

### **5.1. Conrey–Ghosh–Gonek and Bui–Heath-Brown**

CGG's equations (3.24), (3.26) and (3.27) give precisely the two continuous-moment constants used in Theorem 5.9.

Their equations (5.6)–(5.13) give the character decomposition and the bound on \\(\delta\\) used in Section 4.3.

I also checked the conjugations and the additional twist in (4.3). The factor

\\[ \overline\psi(\pm q) \\]

is the correct one: replacing the numerator of the additive character by \\(n\overline q\\) introduces \\(\psi(\overline q)=\overline{\psi(q)}\\), with the parity factor accounting for the other sign.

Finally, the rearrangement in (4.5) agrees with CGG's equation (8.1), with the additional coprimality condition involving the prime family modulus.

I find no error in these adaptations.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://www.sas.rochester.edu\&sz=32)

SAS Rochester+3



Bui–Heath-Brown's discussion on p. 3 explicitly confirms the distinction made in the manuscript: under GRH, a direct Perron shift suffices for the relevant discrete sums; removing GRH from those estimates requires additional machinery.

The present paper uses the former route, consistently with its stated assumptions.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://arxiv.org\&sz=32)

arXiv



### **5.2. Finding 6 — State Liu's test-function assumptions and uniformity range**

Imprecision

**Location:** Page 2, Remark 1.3(a).

Liu's Corollaries 2 and 5 apply to non-negative band-limited Schwartz functions \\(f\\), rather than arbitrary band-limited functions.

Moreover, the smoothed Hardy–Littlewood conjecture in Theorem 4 assumes uniformity for nonzero shifts \\(k\\) satisfying \\(|k|\ll x\\).

The current description is directionally correct, but it can be made exact without significantly increasing its length.

**Source checked:** Liu, *Pair correlation of L-zeros and Hooley's conjecture*, version 1, Theorem 4, equation (1.13), and Corollary 5.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://hexagonmath.org\&sz=32)

hexagonmath.org+1



**Proposed replacement:**

> Liu [16] weights the zeros by \\(|f(\gamma)|^2\\), with \\(f\\) a fixed non-negative band-limited Schwartz function, and obtains \\(2/3-o_f(1)\\) under GRH and \\(11/12-o_f(1)\\) under GRH together with the smoothed Hardy–Littlewood conjecture (1.13), with error \\(O(x^{1/2+\eta})\\) uniformly for nonzero shifts \\(|k|\ll x\\).

### **5.3. Finding 7 — Dickinson's moment is smoothly weighted**

Imprecision

**Location:** Page 3, Remark 1.3(d).

Dickinson's Theorems 1.2 and 1.3 use a smooth weight supported in the height interval. The exponent thresholds are indeed

\\[ \frac12+\frac1{66} \\]

for general coefficients, and

\\[ \frac12+\frac5{128} \\]

under the additional Möbius-coefficient hypothesis.

The \\(0,382\\) result is explicitly a result for simple zeros on the critical line, as the manuscript correctly states.

**Source checked:** Dickinson, arXiv:2211.06264v1, pp. 2–3.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://arxiv.org\&sz=32)

arXiv+1



**Proposed replacement:** Change “integrated over \\(T\le t\le2T\\)” to “smoothly integrated over \\(T\le t\le2T\\)”.

Strictly, the modulus should also be restricted to those for which the primitive family is nonempty when discussing a proportion.

### **5.4. Xu's new bounds**

Both references are correct. I checked version 2, dated 26 November 2026.

Theorem 1 explicitly gives

\\[ \liminf\_{T\to\infty}\frac{N_s(T)}{N(T)} \ge 0{,}7127406684 \\]

under RH.

Proposition 3 gives the weighted family bound \\(0,93508798998\\) under GRH in the Chandee–Lee–Liu–Radziwiłł setting.

The manuscript's \\(0,93508\\) is therefore valid. The description of the method combining mollified moments with a local multiplicity test is also accurate.&#x20;

[image](https://www.google.com/s2/favicons?domain=https://arxiv.org\&sz=32)

arXiv+1



I recommend retaining the qualification that Xu's proof has not been independently checked for this manuscript. Verifying a cited theorem's statement and verifying its proof are different tasks.

## **6. Task D — Additional review of the manuscript as a whole**

I find the architecture internally consistent. The parts of the argument where the family setting differs most substantially from CGG are the exact character average, the smooth Mellin kernel and the pointwise treatment of non-principal twists. These deserve particular attention because agreement with CGG's final constants cannot by itself establish their correctness.

### **6.1. Finding 8 — Make the convergence argument in Lemma 5.5 explicit**

Gap — minor

**Location:** Page 19, Lemma 5.5(a), the initial shifts to \\(\Re z=\Re w=-1/4+\varepsilon\\).

The contour movements themselves are correct, including the additional pole at \\(z+w=0\\). The proof would benefit from explicitly justifying the horizontal limits and convergence, independently of the subsequent small-circle cancellation.

On the shifted contours,

\\[ \Re(1+z+w)\ge1/2+2\varepsilon, \\]

and the arguments of the two reciprocal zeta functions also stay in the zero-free half-plane.

The Euler product \\(A\\) is normally convergent there, provided the shifts \\(\xi,\eta\\) are sufficiently small.

Thus RH gives arbitrarily small polynomial growth in the two imaginary integration variables, while \\(\widehat P(z)\\) and \\(\widehat P(w)\\) each decay at least quadratically.

**Source checked:** Lemma 4.11 and the local Euler product in Lemma 5.5.

**Proposed addition:**

> The contour shifts are justified by Lemma 4.11 and the uniform boundedness of \\(A\\). Away from the indicated poles, the zeta quotient has arbitrarily small polynomial growth in the imaginary variables, whereas \\(\widehat P(z)\\) and \\(\widehat P(w)\\) decay quadratically. Performing the shifts successively, the horizontal integrals vanish and all resulting vertical integrals converge absolutely.

This is analogous to Finding 1 and can be resolved without altering the substance of the proof.

### **6.2. Finding 9 — Specify the logarithmic threshold in Lemma 4.15**

Imprecision

**Location:** Page 16, Lemma 4.15.

The proof uses

\\[ (\log y)^{-i'-j}\le(\theta L)^{-2} \\]

because \\(i',j\ge1\\).

This requires \\(\theta L\ge1\\). The stated condition \\(L\ge40\\) does not by itself guarantee that inequality for every admissible fixed \\(\theta\\).

For example, one could choose \\(\theta=1/100\\) and \\(L=40\\).

The issue is harmless asymptotically because \\(\theta\\) is fixed, and it could also be absorbed into the implied constant.

**Source checked:** The statement and revised proof of Lemma 4.15.&#x20;

cgg-family-revised.pdf

cgg-family-revised.pdf



**Proposed replacement:**

> Assume the Riemann hypothesis and \\(L\ge\max(40,1/\theta)\\).

Alternatively, state the lemma for sufficiently large \\(q\\), depending on the fixed mollifier parameters.

### **6.3. Finding 10 — Clarify the asserted half-length barrier**

Imprecision

**Location:** Page 2, final sentence preceding Remark 1.3.

The text states that both the discrete and continuous sums require \\(\theta<1/2\\).

This is correct for the estimates employed in the manuscript. It is not an intrinsic restriction on the corresponding moments, and the literature discussion immediately afterwards mentions methods going beyond the half-length barrier.

**Source checked:** Proposition 4.10, Theorem 5.6 and Dickinson's Theorems 1.2–1.3.

**Proposed replacement:**

> The estimates used here for both the discrete and the continuous sums require \\(\theta<1/2\\).

This also clarifies where a future improvement of the proportion would require additional analytic input.

### **6.4. Verification of the final assembly of the moments**

I independently checked the combination of coefficients in Theorem 6.2.

Writing

\\[ I=\int_0^1P,\qquad I_2=\int_0^1P^2,\qquad J=\int_0^1(P')^2, \\]

the discrete first moment subtracts the principal contribution

\\[ \frac12-\theta I \\]

from the coefficient one of the \\(R_1\\) contribution.

This produces the first-moment constant

\\[ \frac12+\theta I. \\]

For the second moment, the continuous contributions give

\\[ \begin{aligned} &-\left(1+\frac J\theta\right) +3\left(\frac12+\theta I_2+\frac{J}{3\theta}\right)\\\ &\qquad=\frac12+3\theta I_2. \end{aligned} \\]

Subtracting twice the principal discrete second-moment constant gives

\\[ \begin{aligned} \lambda &=\frac12+3\theta I_2-2Q_2\\\ &=\frac13+\theta I+\theta^2I^2+\frac J{12\theta}. \end{aligned} \\]

The cancellation of the \\(\int P^2\\) terms is exact.

Consequently,

\\[ \lambda= \left(\frac12+\theta I\right)^2 +\frac1{12}+\frac J{12\theta}>0. \\]

This supplies the positivity needed in Corollary 6.5.

There is no missing parity factor or family normalisation in this assembly. The transition from \\(q-1\\) to \\(q-2\\) is absorbed into the error term, as stated.

### **6.5. Verification of the removal of the smoothing**

I checked the argument in Theorem 6.7 for both the lower height limit and the upper tail.

With

\\[ T_1=T/\omega,\qquad T_2=T,\qquad \sigma=\frac{T}{3\omega L^{1/2}}, \\]

one has

\\[ \sigma\ge1 \\]

uniformly throughout the stated height range, provided

\\[ \omega\le L^{\varepsilon_0}/3. \\]

The discarded central interval has relative size \\(1/\omega\\), through the mass identity

\\[ m(w)=\frac T\pi(1-1/\omega). \\]

The contribution of zeros beyond \\(T\\) is \\(O(q\sigma L)\\). Relative to the full family zero count, this is

\\[ O\left(\frac{\sigma}{T}\right) = O\left(\frac1{\omega L^{1/2}}\right). \\]

Both errors tend to zero uniformly in the prescribed height range.

The smoothing removal therefore preserves the limiting lower bound and does not introduce an additional hypothesis.

I also find the explanation in Remark 6.8 consistent with the earlier estimates: the lower height threshold results from simultaneously keeping the trivial-zero residue negligible and controlling the Mellin kernel without a power-of-\\(q\\) loss.

## **7. Section 7 — Provenance and verification**

The condensed section is an improvement over the previous version. It retains the material disclosures while moving detailed experimental records to the repository.

In particular, the manuscript now distinguishes:

- Agreement between language-model instances.
- Numerical and symbolic consistency checks.
- Formal verification of the external GRH theorem.
- Specialist human mathematical review.

These must not be conflated.

The analytic proof of Theorem 1.1 is not formally verified merely because its GRH input has been formally verified.

I recommend preserving the explicit statement that no human specialist has checked the paper.

The summary of the round-1 findings is accurate as far as the three accepted substantive repairs are concerned. After applying the present report, the author can also record that the objection to Lemma 4.6 was withdrawn following inspection of the original LaTeX fractions.

I cannot independently verify the repository's provenance records because those files were not included in the review material.

## **8. Summary of findings requiring action**

| No. | Location           | Classification | Consequence                                                  |
| --- | ------------------ | -------------- | ------------------------------------------------------------ |
| 1   | Lemma 4.15         | Gap            | Explicit contour convergence justification                   |
| 2   | Lemma 4.15         | Imprecision    | Exclude the retained main term from the error statement      |
| 3   | Theorem 5.6        | Error          | Add large-\\(q\\) qualification                              |
| 4   | GRH formulation    | Imprecision    | Separate conductor one and non-principal characters          |
| 5   | Introduction       | Imprecision    | Distinguish additive and relative asymptotics                |
| 6   | Liu citation       | Imprecision    | Specify test functions and shift range                       |
| 7   | Dickinson citation | Imprecision    | Specify smooth integration                                   |
| 8   | Lemma 5.5(a)       | Gap            | Explicit contour convergence justification                   |
| 9   | Lemma 4.15         | Imprecision    | Specify \\(\theta L\ge1\\) where needed                      |
| 10  | Introduction       | Imprecision    | Restrict half-length barrier statement to the estimates used |

The two identified gaps are omissions of standard analytic justification, for which the necessary bounds are already available in the manuscript.

The statement error in Theorem 5.6 concerns its finite-\\(q\\) domain and does not invalidate its intended asymptotic application.

**None of these findings requires changing the main theorem, the mollifier, the leading constants or the height range.**

## **9. What I did not check**

The scope and limitations of this review should be recorded alongside its conclusions.

| Component                                          | Extent of verification                                                                                       |
| -------------------------------------------------- | ------------------------------------------------------------------------------------------------------------ |
| Revised contour arguments                          | Detailed mathematical check                                                                                  |
| Euler-product factorisation relevant to Lemma 4.15 | Independently checked                                                                                        |
| Logarithmic powers in the new residue bounds       | Independently recomputed                                                                                     |
| CGG discrete and continuous constants              | Compared with the original published paper                                                                   |
| CGG character decomposition                        | Compared with equations (5.6)–(5.13)                                                                         |
| Optimisation in Lemma 6.6                          | Independently derived                                                                                        |
| Final moment assembly and smoothing removal        | Independently checked                                                                                        |
| Numerical constants throughout Section 3           | Read, but not exhaustively recalculated in this round                                                        |
| Davenport, Titchmarsh, Whittaker–Watson            | Standard results assessed for applicability, but original books not inspected                                |
| Lean proof                                         | Published verification record and theorem statements inspected; proof not independently compiled or replayed |
| Liu, Dickinson and Xu                              | Relevant theorem statements verified; complete proofs not refereed                                           |
| Other references in Remark 1.3                     | Not exhaustively reverified                                                                                  |
| Project repository and verification scripts        | Not inspected or executed                                                                                    |
| Numerical experiments at large prime moduli        | Not performed                                                                                                |
| Exhaustiveness of the literature search            | Not established                                                                                              |

I have reviewed the revised manuscript as a whole, with considerably greater scrutiny of the repaired contour arguments and their dependencies than of the unchanged numerical estimates.

## **10. Final referee recommendation**

Minor revision

Second-round assessment

Principal discrete-moment repair

Accepted

Small-contour cancellation

Accepted

Restoration of the excluded diagonal terms

Accepted

Holomorphic shifted remainder

Accepted

Mollifier optimisation

Accepted

Logical treatment of GRH

Accepted

Remaining local corrections and clarifications

Minor

I recommend the following order of revision:

1. Add the contour convergence justifications in Lemmas 4.15 and 5.5.
2. Correct the large-\\(q\\) qualification in Theorem 5.6.
3. Apply the remaining statement and citation clarifications.
4. Update the provenance record with the results of this review.
5. Seek a human specialist's review, concentrating on Sections 3 and 4.

Unlike round 1, I have not identified an omitted residue, an incorrect leading term or a defective cancellation that requires a substantive reconstruction of the analytic argument.

The proposed result remains

\\[ \boxed{ \sum\_{\chi\ne\chi_0}N_s(T,\chi) \ge \left(\frac{19}{27}-o(1)\right) \sum\_{\chi\ne\chi_0}N(T,\chi) } \\]

uniformly for

\\[ (\log q)^{1/2+\varepsilon_0} \le T\le(\log q)^A. \\]

**My conclusion is that the principal repairs have succeeded.** The revised draft provides a mathematically coherent argument for transferring the CGG bound to the prime-modulus family at polylogarithmic height. The remaining findings are local and repairable, and I see no reason arising from this review to weaken the claimed result.

This is a favourable second-round assessment, not a certification of the proof.
