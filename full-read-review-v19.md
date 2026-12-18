# Full-read referee report — `latex/family-theorem.tex`, Version 1.9-draft (build `5d2f276`)

**Reader:** first-time referee, read end to end (2935 lines / 36 pp), no prior review consulted
before forming findings.
**Date of read:** 2026-08-17.
**Method:** complete linear read; then (a) mechanical extraction and check of every `\label` /
`\ref` / `\cite` pair, (b) independent recomputation of 16 numerical claims (largest-root
solves, closed-form re-derivations, an exhaustive congruence enumeration, and a numerical
integral), (c) line-by-line re-derivation of the five inlined proofs.

Severity key: **CRITICAL** = the document, read as written, does not establish what it says it
establishes, or contains a self-contradiction at a load-bearing joint. **MAJOR** = a claim that
is wrong, unsupported, or inconsistent and that a referee will demand be fixed before
acceptance. **MINOR** = a real defect with no consequence for the mathematics. **NIT** =
cosmetic.

---

## Summary of counts

| severity | count |
| --- | --- |
| CRITICAL | 1 |
| MAJOR | 4 |
| MINOR | 12 |
| NIT | 7 |

---

## What is right, stated first

Because most of what follows is negative, the positive verification should be on the record.

* **The five inlined proofs are correct as written.** I re-derived each one independently.
  * §3 rank–trace (Lemma 3.2): Step 1's matrix inequality is correct in every step —
    the $Q_+Q_-=0$ cross-term vanishing, dropping $\tr(PQ_+)\ge0$, von Neumann, the split
    $x^2\ge cx-c^2/4$ on $i\le r$ against $(p_i-n_i)^2=n_i^2$ on $i>r$, and $x^2\ge2cx-c^2$ on
    the positive part. The stated equality case $P=\tfrac c2\Pi_1$, $Q=c\Pi_2$ checks exactly
    ($\tfrac{c^2}4r+c^2b$ on both sides). Step 3's counting arithmetic
    ($4s_2+4p\le2N(I')-2s_1$, hence $3s_1+4s_2+4p\le s_1+2N(I')$) is correct, and the
    distinct-zero regrouping $3s_1+4s_2+4p=2(s_1+s_2+p)+(s_1+2s_2+2p)$ is an identity.
    No circularity: Lemma 3.2 uses only Lemma 3.1, which precedes it.
  * §3 tail (Lemma 3.4): the monotonicity computation
    $(\log F)'=\frac{2w}{1+wr}-\frac2r-c_\varrho\sqrt{w/r}=-\frac{2}{r(1+wr)}-c_\varrho\sqrt{w/r}$
    is an identity; the substitution $r=s^2/w$ gives
    $\int_D^\infty e^{-2c_\varrho\sqrt{wr}}dr=w^{-1}(\sqrt{wD}/c_\varrho+1/(2c_\varrho^2))e^{-2c_\varrho\sqrt{wD}}$
    exactly as printed; $4e^{2/3}=7.7909\le8$ holds; the shell-sum substitution to
    $\tfrac{2}{w^{3/2}}\int s^2e^{-2c_\varrho s}ds$ and its $D_0/(c_\varrho\sqrt w)$ evaluation
    are right. The footnote correcting $\sqrt{D_0}\to D_0$ is correct.
  * §4 trace (Lemma 4.1): $P_{X,\chi}=-\tfrac1\pi\Re S_\chi$, the $c_n$ identity, the passage
    $\avg_\chi P=-\tfrac1\pi\sum\Lambda(n)n^{-1/2}c_n\cos(\tau\log n)$, and
    $\sqrt X/q\le q^{-1/2}T^{1/2}$ all check.
  * §4 diagonal (Lemma 4.3) and Lemma 4.2: the orthogonality identities are exact, and
    $(\varphi(q)-1)/(q-2)=1$ for prime $q$ is right.
  * §4 congruence (Lemma 4.4): cases (i)–(iv) are each individually sound; case (iii)'s
    $j\equiv(q-2)n$ pinning is correct; case (iv)(a)'s "at most four classes, at most one
    representative in $[1,X]$ under $X<q/2$, and $m^2\equiv1\Rightarrow m=1$" is correct.
  * Appendix B Lemma F: identities (i)–(ii) are exactly right, including the $(q-3)/2$
    even-block count and the placement of the $-1$ correction; the $X<q/2$ (not $X<q$)
    distinction for the $m\equiv-n$ class is correctly identified and correctly used.
* **Every `\label` in the file is defined exactly once and every `\ref` resolves.** 27 labels,
  25 referenced, no dangling references, no duplicates. (`thm:main` is defined and never
  referenced — see NIT-1.)
* **The quantitative audit is astonishingly accurate.** I re-solved A7 and A8 from scratch. My
  largest roots: A7 at $\varepsilon_0=2$: $10^{77.1355}$ (paper: $10^{77.14}$); A7 at
  $\varepsilon_0=1$: $10^{169.4467}$ (paper: $10^{169.45}$); A8 at $\varepsilon_0=0.5$:
  $10^{913.6382}$ (paper: $10^{913.64}$). The *binding-condition assignments* in the table are
  also right and are not obvious: at $\varepsilon_0=0.5$ the A7 root is only $10^{361.3}$ so A8
  binds, and at $\varepsilon_0=1,2$ the A8 roots are $10^{26.4}$ and $10^{5.7}$ so A7 binds.
  The A5 band $[7.0555,32.1790]$, $\varepsilon_0^*=1.5098103$, and the crossovers
  $10^{3.9656}/10^{86.7207}/10^{92990.596}$ all reproduce to every digit quoted.
  The Part II closed form re-derives exactly: $m_F(\lambda)=1+1/(3\lambda^2)$ for
  $\lambda\in(1,2)$, hence $H_2=1-1/(3\lambda^2)$, $H_2(1)=2/3$, $H_2(2)=11/12$.
  The eight $m^2\equiv\pm1$ instances for $q<400$ are exactly
  $(5,2),(17,4),(41,9),(73,27),(193,81),(241,64),(257,16),(313,25)$ — the count and all four
  quoted examples are right.

That is a high standard of numerical hygiene, and the findings below should be read against it.

---

## CRITICAL

### C-1. The (R2)/Lemma-5.4 error is accounted for twice, incompatibly; under the document's own main term the newer accounting makes the term diverge for $\varepsilon_0\le1$.

This is the one place where the two directions the document has been pushed in have collided,
and it sits on top of (G1), the item the paper itself calls "the highest-priority mathematical
task of the three".

**Accounting A** — Appendix B.6, line 2696, and repeated verbatim in §6 step (R2), line 1700:

> "collected, $\mathcal E_1 + \mathcal E_2 \ll L^3 l^2\cdot(\log\text{-factors})$ against the
> main term $\asymp L^2Tl$, a ratio $\asymp Ll/T \asymp l^2/T = (\log q)^{-\varepsilon_0} = o(1)$."

**Accounting B** — §7 (G1), lines 1798–1815, added in the late reversal batch:

> "Its Lemma~5.4 proof carries $|\mathcal E_1| \ll L^3B^2\log L$ and
> $|\mathcal E_2| \ll L^2\Psi_0B\cdot BL\ell \ll L^3B^2\ell\log L$ […] Substituting
> $B^2 \to \ell^2$ into the source's *stated* conclusion in fact gives an error-to-main ratio
> $\ell\log\ell/T \asymp (\log q)^{-1-\varepsilon_0}\log\log q$ — a full $\log q$ *better* than
> the $(\log q)^{-\varepsilon_0}$ this article claims for the step."

These cannot both be right, and the document notices the discrepancy without diagnosing it.
Three separate defects are entangled:

1. **The error bounds disagree by a factor $\ell$.** Accounting B's own quoted source bound,
   at $B^2=\ell^2$, is $|\mathcal E_2|\ll L^3\ell^3\log L$. Accounting A collects
   $\mathcal E_1+\mathcal E_2\ll L^3l^2\cdot(\log\text{-factors})$ — smaller by $\ell$.
   B.6 cannot be right if (G1)'s transcription of the source is right.
2. **The main terms disagree by a factor $L^2$.** §6 states the exact identity
   $L^2\tr\widetilde G_\chi^2=\iint K^2\nu\nu'$ (line 1655), and B.6 *defines*
   $\mathcal E_1:=\iint(K_d^2-K_\infty^2)\nu\nu'$ — i.e. on the $\iint$ scale. But B.6 then
   compares it against "the main term $\asymp L^2Tl$", which is the $\tr\widetilde G^2$ scale.
   Working the identity out: $\iint K^2\nu\nu' = \|G_\chi\|_F^2 = (aL^2)^2\|\widehat
   G_\chi\|_F^2 \asymp L^4Tl$, so the main term on B.6's own scale is $L^4Tl \asymp L^3Tl^2$,
   not $L^2Tl$. Accounting B's ratio $\ell\log\ell/T$ is exactly what you get with the correct
   $L^3\ell^2T$; B.6's is what you get with the wrong one.
3. **The consequence, if a reader takes B.6's main term at face value.** Combining B.6's stated
   main term $L^2Tl$ with (G1)'s stated $|\mathcal E_2|\ll L^3\ell^3\log L$ gives ratio
   $L\ell^2\log L/T \asymp (\log q)^{1-\varepsilon_0}\log\log q$, which is **not $o(1)$ for
   $\varepsilon_0\le1$** — it kills two of the three $\varepsilon_0$ columns of the entire
   audit. That is a reading the document as written permits, and an unfriendly referee will
   take it.

I believe Accounting B is the correct one and that B.6's "$\asymp L^2Tl$" is simply the wrong
scale (its two errors partially cancel, which is why the final $Ll/T$ is merely conservative
rather than catastrophic). But the document must say so. As it stands, (G1)'s central
reassurance —

> "Nothing in this route can therefore produce a $(\log q)^C$; the worst conceivable loss is a
> power of $\log L = \log\log q$, and the earlier version's warning that 'a hidden $(\log q)^C$
> can destroy the $o(1)$ for $\varepsilon_0 < C$' is withdrawn." (lines 1806–1810)

— is a withdrawal of a warning that the document's *own* B.6 numbers, unrepaired, still
substantiate. This is precisely the interaction bug the read was commissioned to find: the
reversal edit corrected the risk assessment without correcting the accounting the risk
assessment contradicts.

**Fix:** pick one scale, state it once, and either correct B.6's main term to $\asymp L^3Tl^2$
(and its collected error to $L^3l^3\log L$) or renormalise $\mathcal E_1,\mathcal E_2$ by
$L^2$ at the point of definition. Then re-derive the single ratio and use it in both places.

A related, smaller symptom of the same collision: B.6 says $\Psi_0$ "enters the source's
end-effect bounds linearly in $\mathcal E_2$ […] and **quadratically** in $\mathcal E_1$"
(lines 2665–2667), whereas (G1) quotes $|\mathcal E_1|\ll L^3B^2\log L$ — linear in $\log L$.

---

## MAJOR

### M-1. The assembled error budget omits the (R2) end-effect term entirely.

Condition A8 (line 283) is

> "$8\pi(\log q)^{-\varepsilon_0} + 4D_0/T + l/T + q^{-1/2} < H(\lambda(q))$"

and the explicit error display (lines 345–349) is

> "$\tfrac23 - \frac{\avg s_1}{\avg N} \le \frac{2/3}{\log\log q} + \frac{8\pi}{(\log
> q)^{\varepsilon_0}} + O\bigl((\log q)^{-1-\varepsilon_0}\bigr)$".

Neither contains the (R2) end-effect error. The §5 uniformity table (lines 1613–1643), which
explicitly "replaces any 'all errors are uniform' claim", lists five error terms — trace,
$m\equiv\pm n$, $mn\equiv\pm1$, tail/window, $H(\lambda(q))-2/3$ — and again omits it. Yet §6
(R2) and B.6 both rate that error at $(\log q)^{-\varepsilon_0}$, i.e. *the same order as the
only $\varepsilon_0$-term that is budgeted*; at minimum the constant $8\pi$ would have to
absorb it, and A8's quoted roots would move. Under the (G1) reading the term is
$(\log q)^{-1-\varepsilon_0}\log\log q$, which is still not $O((\log q)^{-1-\varepsilon_0})$ and
so is still outside the display's last term.

Lemma 4.1's own note (lines 1058–1061) shows the authors know these objects exist —
"the source paper's $\mathcal E_1$, $\mathcal E_2$ denote the unrelated lattice end-effects of
step (R2) and Appendix B.6" — which makes the omission from the budget harder to defend, not
easier.

### M-2. The constant $8\pi$ in A8 and in the explicit error display is not derived, and the audit is extremely sensitive to it.

Lemma 4.4's justification (lines 1400–1403) reads:

> "(with constant $\asymp 8\pi$: $(\log qX)^3 \approx 8(\log q)^3$ against $Tl \asymp (\log
> q)^{3+\varepsilon_0}$; the specialization $\varepsilon_0 = 1$ gives $8\pi/\log q$)"

The computation shown yields **8**, not $8\pi$: $8(\log q)^3/(\log q)^{3+\varepsilon_0} =
8(\log q)^{-\varepsilon_0}$. If instead the intended denominator is $\avg N$, and Lemma 4.1
Step 4 states $\avg N\asymp Tl/2\pi$, the constant is $16\pi$. The factor $\pi$ appears from
nowhere and in the wrong place. This matters a great deal, because A8 is the *binding*
condition at $\varepsilon_0=0.5$ and the constant drives its root. Recomputing A8's largest
root with the three candidate constants:

| constant | $q_0(0.5)$ |
| --- | --- |
| $8$ | $10^{121.44}$ |
| $8\pi$ (as printed) | $10^{913.64}$ |
| $16\pi$ | $10^{3356.90}$ |

Three orders of magnitude *in the exponent* ride on an undocumented $\pi$. The same constant
propagates into the crossover criterion $12\pi\log\log q$ and thus into all three crossover
moduli, and into $q_0(\varepsilon_0)^2$ for the unweighted bridge. The paper is otherwise
scrupulous about rounding direction; it should be equally scrupulous here.

### M-3. Lemma F's emphasised freestanding claim is contradicted two paragraphs later.

Line 2417–2418, italicised, immediately after the statement of Lemma F:

> "*No lemma of Section~\ref{sec:prime} or Section~\ref{sec:reduction} is used.*"

`sec:prime` is §4. But B.3 Step 1 (line 2437) opens "By Lemma~\ref{lem:chars}, $\avg_\chi
\chi(m)\bar\chi(n) = [\varphi(q)\mathbf 1_{m\equiv n(q)}-1]/(q-2)$", and Step 2 (line 2457–2458)
uses "the parity-resolved orthogonality of Lemma~\ref{lem:chars}" — Lemma 4.2, which is in §4.
B.1 additionally imports the definitions of $P_{X,\chi}$ and $\nu_{X,\chi}$ from Lemma 4.1.

No cycle results (Lemma 4.2's proof is pure finite group theory and touches nothing in §6), so
the substance is fine. But this is the single sentence on which the decoupling — and hence the
acyclicity claim that (R5), §7 (G2) and B.5 all lean on — is asserted, and it is false as
written. A referee who checks one sentence in this appendix will check that one. Rewrite as
"no lemma of §4 or §6 other than the character-orthogonality identity Lemma 4.2, whose proof
is independent of both".

### M-4. The Garunkštis–Paliulionytė exclusion does not follow from the evidence offered, and the same paragraph concedes as much.

Lines 594–606:

> "Three things follow, and nothing more: the result is a *simple*-zeros proportion […]; it is
> conditional […]; and it is a $t$-aspect statement for $L$-functions of a modulus held fixed,
> hence in the same mutually-exclusive hypothesis class as the Bauer/Wu/Dickinson rows, not in
> the polylog window of this draft."

followed six lines later by

> "the precise height condition, the modulus uniformity and the numerical constant are *not*
> verified here"

and then

> "It does not occupy the cell claimed above."

The third of the "three things" does not follow from the quoted abstract, which says only "we
obtain an analogous theorem for Dirichlet $L$-functions and apply it to prove a similar result
regarding simple zeros" — nothing about $t$-aspect, nothing about a fixed modulus, nothing
about height. The paragraph therefore asserts an exclusion it simultaneously says it cannot
check, and that exclusion is load-bearing for the novelty claim made in the abstract
("a cell that […] no prior theorem occupies") and in the bridge remark ("the first proportion
of its kind"). The right move is to state that the row's placement is *unverified* and that the
novelty claim is conditional on it — the document already does exactly this kind of
conditionalisation elsewhere and should do it here.

---

## MINOR

### m-1. Appendix A.1's Cauchy chain has the wrong intermediate constant.

Line 2261–2266:

> "$|h^{(k)}(t)| \le k!\,(2/t)^k \sup_{|z-t|=t/2}|h| \le k!\,(2/t)^k\,\e^{-2/(9t)}$; maximizing
> $t \mapsto (2/t)^k \e^{-2/(9t)}$ at $t = 2/(9k)$ yields $\|h^{(k)}\|_\infty \le k!\,(3k)^k
> \e^{-k} \le (k!)^2\,9^k$ using $k^k \le \e^k k!$"

The maximum of $(2/t)^ke^{-2/(9t)}$ at $t=2/(9k)$ is $(9k)^ke^{-k}$, **not** $(3k)^ke^{-k}$
(verified numerically at $k=1,2,5$: $3.3109$, $43.849$, $1{,}243{,}341$ — these are $(9k)^ke^{-k}$
to full precision). As printed, the chain then gives $(k!)^23^k$, and base 3 would produce a
Gevrey exponent $2/\sqrt3=1.1547$, not the $2/3$ used throughout. The final bound $(k!)^29^k$
is correct and everything downstream is safe, but the display is wrong and a referee will stop
at it, because this is the derivation of the exponent the whole tail estimate rests on.

(Also, though harmlessly: the disc bound $\sup_{|z-t|=t/2}|h|\le e^{-2/(9t)}$ is lossy — the
true supremum is $e^{-2/(3t)}$, attained at $z=3t/2$, verified numerically. Worth a word, since
the reader will wonder where $9$ came from.)

### m-2. Two different values quoted for the same crude-form exponent.

Line 825–826 (proof of Lemma 3.3): "the crude $18^k$-form would only give exponent
$0.44\sqrt\beta$". Appendix A.2, line 2276: "the crude $2^k$-form would only give
$\approx 0.47$". Both refer to base $9\cdot2=18$; the value is $2/\sqrt{18}=0.4714$. The $0.44$
is wrong.

### m-3. A surviving instance of exactly the round-down defect the document twice announces having repaired.

Lines 374–377: "$H(\lambda(q)) \ge 0.6044$, the value of Sono's conductor-averaged theorem,
needs $\log\log q \ge 12.15$ ($q \ge 10^{81900}$)". The exact requirement is
$\log\log q\ge12.14734$, i.e. $\log_{10}q\ge81904.13$. The quoted $10^{81900}$ is rounded
**down** — against the rule stated twice in the same section ("the quoted thresholds round them
*up* […] a threshold rounded down is a threshold this article does not have"; "earlier versions
quoted $10^{169}$ and $10^{77}$, rounded down, against their own stated rule"; "earlier versions
quoted $10^{10^{29}}$, again rounded down"). The neighbouring $H\ge0.5$ figure ($10^{93.5}$
against exact $10^{93.527}$) and the $H\ge2/3-0.01$ figure ($1.7276\cdot10^{29}$, exact) are
both correct. Only this one was missed.

### m-4. "$D_0/T < 0.14$ always" contradicts the $\varepsilon_0=0$ analysis in the same section.

Line 295: "A6 holds throughout ($D_0/T < 0.14$ always)". Line 363–364: at $\varepsilon_0=0$
"the buffer return $N(I'\setminus I) \asymp D_0 l$ has ratio to the budget tending to
$(3/8)^2 = 9/64$". $9/64 = 0.140625 > 0.14$. Numerically the supremum of $D_0/T$ over
$\varepsilon_0\in[0,2]$ and $\log q\in[3,203]$ is $0.1009$, so "always" is false only in a
limit that the standing hypothesis $\varepsilon_0>0$ excludes — but the two sentences as
written contradict each other and both are in §1.

### m-5. A8 applies the certificate's factor 4 to the buffer term but not to the trace terms.

A8 reads $8\pi(\log q)^{-\varepsilon_0} + 4D_0/T + l/T + q^{-1/2} < H(\lambda(q))$. The $4D_0/T$
correctly carries the 4 coming from $2N(I')/\avg N = 2(1+2D_0/T)$. But the trace error enters
through $4\tr\widehat A_\chi/\avg N = 4(1+O(\mathcal T_q))$ with
$\mathcal T_q\ll l/T + q^{-1/2+o(1)}$ (Lemma 4.1, Step 4), so those two terms should be $4l/T$
and $4q^{-1/2}$. They are numerically negligible at the roots, so no threshold moves — but the
budget is inconsistent with itself, and the whole point of §1's audit is that it is not.

### m-6. (G1) attributes a quotation to the wrong appendix subsection.

Line 1789–1790: "(Appendix~B.6's ``single genuinely open item'' *within* (R2))". The phrase is
in **B.5**, line 2613–2614: "Second, and this is the single genuinely open item in (R2):
whether the source paper's Lemma~5.4 survives…". B.6 is the import specification.

### m-7. $\varepsilon$ used undeclared, and with two meanings inside one lemma.

Lemma 4.4's display and scope note (lines 1371, 1381, 1526) state the hypothesis as
"$T\ge(\log q)^{2+\varepsilon}$", but §1 defines only $\varepsilon_0$; and the same proof uses
$\varepsilon$ for an unrelated divisor-bound loss at line 1517 ("divisor-pair counting on
$mn = kq\pm1$ […] gives $X^{1+\varepsilon}/q$"). §6 (R2) line 1702 repeats the undeclared
$\varepsilon$. One symbol, two meanings, one lemma.

### m-8. $\ell$ and $l$ are explicitly distinguished and then used interchangeably.

§1 defines $\ell := \log q$ and $l := \log\frac{qT}{2\pi}$ and relies on the distinction (A5 is
stated in terms of both). But the §5 uniformity table writes "$o(T\ell)$" twice (lines 1623,
1629) where $o(Tl)$ is meant, and §7 (G1) runs its entire accounting in $\ell$
("$B^2\to\ell^2$", "$\ell\log\ell/T$", "$L\ell/T\asymp\ell^2/T$") for quantities that B.6
writes in $l$. Since the whole point of C-1 is that two accountings of the same object
disagree, having them written in two different (formally distinct) symbols is not helping.

### m-9. Three inconsistent smoothness statements about the window and its predecessor.

Abstract, line 65: "where the source's profile is $C^3$". Lemma 4.3, line 1300: the source's
own minimal hypothesis list is "$\varphi \in C_c^2$ even". Lemma 4.1 Step 1, line 1071: "$\varphi$
is $C^2$" — said of *our* window, which is Gevrey-2 and hence $C^\infty$. None of the three
cross-references the others, and the abstract's rhetorical point ("stronger smoothness class")
is made against $C^3$ while the actual hypothesis being satisfied is $C^2$.

### m-10. Case (iv)(a)'s diagonal bound drops the weight it just established, and underclaims by $\sqrt q$.

Lines 1506–1509: "the same-sign weight $2/\log(m^2)$ applies unchanged, and the total
contribution is $\ll \sum_m \Lambda(m)^2 m^{-1}(\log m)^{-1} \ll \log X = O(\log q)$". The
per-pair weight was established four lines earlier as "$\le 2\pi bL\cdot2/\log(mn)\ll L$", so
the honest figure is $\ll L\log X\asymp(\log q)^2$ (still absorbed by the standalone
$(\log qX)^3$ term, so nothing breaks). Conversely, the argument has just shown that **at most
one $m$ survives per modulus** and that $m^2\ge q-1$ for it, so the true contribution is
$O((\log q)^2/\sqrt q)$ — the stated $O(\log q)$ underclaims by a factor $\sqrt q$. Both
directions are wrong at once; say what the argument actually gives.

### m-11. Twelve of fifteen bibliography entries are never cited.

Only `paper`, `Bom00` and `GP25` are `\cite`d. `CLLR`, `Ozluk`, `CIS`, `CIS2`, `Dickinson`,
`Wu2019`, `Wu2016`, `QinWu`, `Bauer`, `HR`, `SS`, `Sono` appear only as names in running text
and in the §2 comparison table. With a manual `thebibliography` this compiles silently, but the
table — which is the paper's positioning argument — has no link to its own references, and
"CLLR's Lemma 5", "CLLR's Lemma 9", "the source's Remark 5.9" are unresolvable without them.

### m-12. §11's Vinogradov exponent arithmetic appears inverted.

Lines 2186–2188: "Vinogradov completion gains $\sqrt k$ only for $k \le X^{2/5}$, i.e.
$\lambda \ge 5/2$." With $X=Q^\lambda$ and the conductor range $k\le Q^{\lambda-1+\delta}$,
$k\le X^{(\lambda-1+\delta)/\lambda}$, and $(\lambda-1)/\lambda \le 2/5 \iff \lambda\le5/3$.
The condition therefore *holds* for $\lambda\lesssim5/3$ and fails above it; "$\lambda\ge5/2$"
does not follow from anything stated. Since the sentence's job is to close off a candidate
route, it needs to be right (or the intermediate step needs to be shown).

---

## NIT

* **NIT-1.** `\newtheorem*{theoremstar}{Theorem 1.1}` hard-codes the number, so the shared
  theorem counter is never advanced and the bridge corollary will print as **Corollary 1.1**
  next to **Theorem 1.1**. `\label{thm:main}` is defined and never referenced; instead the
  literal string "Theorem 1.1" appears 14 times and would all have to be hand-edited if a
  numbered theorem is ever added to §1.
* **NIT-2.** Lemma 3.1 is grammatically broken: "…is invariant under $\rho\mapsto1-\bar\rho$
  […], and since $\varphi$ is real and even, so $G_\chi$ is real symmetric and the source
  paper's Proposition~4.1 holds…" (line 617–619).
* **NIT-3.** Theorem 1.1's display writes $N^{s}_{0,\chi}(T,2T)$ and $N_\chi(T,2T)$ with an
  open right endpoint, where §1 defines $I := (T,2T]$.
* **NIT-4.** §9 cites "the Özlük--CLLR Lemma~9 function" without saying which paper's Lemma 9
  (§10 similarly cites "CLLR's Lemma 5" and "$S_{U_0}/S_{L_0}$" with no locator).
* **NIT-5.** §1 defines $\lambda := 1-1/\log\log q$ as part of the standing setup, but §4, §5
  and §6 all open "Fix $\lambda < 1$" and treat $\lambda(q)$ as an endgame specialisation. The
  setup should introduce $\lambda$ as a free parameter and name $\lambda(q)$ separately;
  as written, "Fix $\lambda<1$" reads as re-fixing something already fixed.
* **NIT-6.** §10's "at a doubled constant: $D_0 \le 0.57\,l^2$ at $\lambda = 2-\delta$ against
  Part~I's $0.14\,l^2$" — the linear constant $3\lambda/8$ doubles but $D_0$ quadruples
  ($0.5625/0.1406=4$); and this "$0.14$" is $D_0/l^2$ while the A6 row's "$0.14$" is $D_0/T$.
  Same number, two quantities, twenty pages apart.
* **NIT-7.** Lemma 4.1 invokes Lemma 4.2, which is stated after it. Harmless (4.2 is
  independent) but it forces a forward read in the first proof of the section.

---

## On the four questions the read was commissioned to answer

**(1) Coherence.** The abstract, the Theorem 1.1 status note, §7's (G1)–(G3) and the
conditional-admissibility section agree on the *count* and the *content* of the three open
items — three items, correctly and identically characterised in all four places, with the
history of how each was narrowed correctly recorded. That is genuinely well done and is not
what I expected to find after ~30 edits. Coherence fails in exactly one place, and it is the
place the reversal edit touched: (G1) versus B.6 and (R2) (C-1). Everything else in the
coherence audit passed.

**(2) Interaction bugs.** Three found, all in the reversal batch's blast radius: C-1 (the new
(G1) risk assessment contradicts the older B.6 accounting it was written to reassure about);
m-6 (the new (G1) text mis-locates its own quotation from B.5 as B.6); m-3 (the round-down
rule, loudly announced as repaired in three places, survives unrepaired in a fourth).
I found **no** case of an early hedge surviving after the claim it hedged was corrected — the
de-hedging pass appears to have been thorough. The corrections themselves are what introduced
the new inconsistencies.

**(3) Proof quality.** All five inlined proofs are complete and correct as written, use only
hypotheses available at the point of use, and are free of circularity. See "What is right".
The one structural forward dependency (Lemma 4.4's weights, certified in §6 (R5)) is disclosed,
argued to be one-directional, and correctly identified as resting on the unaudited (5.10)
import. That is the right architecture and the right disclosure.

**(4) Are (G1)–(G3) at the right strength?**

* **(G1) is currently *understated*, and the understatement is the bug.** The paragraph
  withdraws a $(\log q)^C$ warning on the strength of an accounting (B.6) that, as printed,
  still supports it (C-1). Once the scale mismatch is fixed the withdrawal is probably
  correct — but it is not correct *as the document currently justifies it*. Restate after
  fixing B.6.
* **(G2) is at the right strength**, and the honest self-report of the $2\pi bL$-versus-$bL/\pi$
  normalisation error is the strongest passage in the paper. The "acyclic graph whose source
  node is an unaudited import is not a closed argument" framing is exactly right and should not
  be softened.
* **(G3) is at the right strength**, possibly a touch conservative: the $\ell_{1,\chi}=l+2\log2-1$
  discrepancy is correctly identified as a relative $O(1/l)$ and correctly *not* dismissed. The
  narrowing away from the earlier "unspecified import cited to §5.2" is well documented.
* **Missing from the list:** the (R2) error's absence from the error budget (M-1) is not
  covered by any of (G1)–(G3), and the undocumented $8\pi$ (M-2) is not covered either. Neither
  belongs in (G1)–(G3), but both belong in the "status of this audit" paragraph, which
  currently discloses only "parts of the tail estimates still carry implicit $\ll$-constants".

**(5) Overclaims and underclaims.** Overclaims: M-4 (the GP25 exclusion) is the only one I
would call a genuine overclaim; the "first in the cell" novelty claim is otherwise carefully
and repeatedly hedged, and the refusal to claim a record against either neighbouring cell is
correct and unusual. Underclaims: (G1)'s withdrawn warning is stated as if the article's own
$(\log q)^{-\varepsilon_0}$ were the honest figure when the same paragraph derives a figure a
full $\log q$ better (C-1); m-10 underclaims the case-(iv) diagonal by $\sqrt q$; Lemma 3.4's
"we in fact prove the stated display with $L^{-1}$ in place of $L$. We keep the source's
lossier shape" is a *declared* underclaim and is fine as is.

**(6) What would embarrass us in front of an expert**, ranked: (i) C-1, because it is a
self-contradiction sitting on the paper's own highest-priority open item, and because the
harmful reading is the literal one; (ii) M-3, because "No lemma of Section 4 is used" followed
by "By Lemma 4.2" two paragraphs later is the kind of thing a referee quotes in the first
paragraph of their report; (iii) M-2, because a paper this careful about rounding direction
cannot have an undocumented $\pi$ in its binding constant; (iv) m-1, because the Gevrey
exponent is the paper's one genuinely new technical ingredient and its derivation has a wrong
constant in the second line.

---

## Verdict

**Major revision, on bookkeeping rather than on mathematics.**

The mathematics I could check is right. The five inlined proofs are correct. The numerical
audit is accurate to every digit it quotes, in 15 of 16 independent recomputations. The
declared-gaps discipline is honest, unusually so, and the (G2) self-report of the article's own
normalisation error is a model of how to do this. The positioning against prior work is
carefully argued and correctly refuses the record claims it could have made.

What the document cannot go out with is C-1: two incompatible accountings of the same error
term, one of them added by the last edit and presented as a puzzle ("a full $\log q$ better")
rather than as a correction, with the harmful reading being the literal one and the harm being
that the $o(1)$ fails for $\varepsilon_0\le1$. That is a one-afternoon fix — pick a scale,
re-derive one ratio, restate (G1) and B.6 in the same symbols — but it must be done before
anyone outside sees this, because it is located exactly where an expert will look first.

M-1 and M-2 are the same class of defect: the error budget in §1 is presented as the paper's
quantitative bona fides, and it is missing a term and carrying an underived constant. Fixing
both will move the quoted $q_0$ values; that is fine and should simply be done and recorded in
the same style as the other threshold corrections already documented in §1.

M-3 and M-4 are single-sentence fixes with no mathematical consequence, and both are in
sentences that a hostile reader will reach early.

Nothing I found undermines Theorem 1.1's architecture, the inertia port, the family-averaging
mechanism, or the Part II certificate arithmetic. The paper's problem right now is that it has
been edited more times than it has been read.

---

## Postscript: relation to `full-read-review-v17.md` (read only after the above was written)

The v1.7 report found 2 CRITICAL, 9 MAJOR, 19 MINOR. Comparing:

**Fixed, and fixed well** (i.e. I did not find them, reading fresh): v17's C1 (contradictory
circularity verdicts) — now one consistent story across §6 (R5), §7 (G2) and B.5, with the
"acyclic graph whose source node is an unaudited import is not a closed argument" framing that
is better than either of the two verdicts it replaced; C2 (Part II importing what Lemma 4.4's
scope excludes) — now the explicit "Which pieces of Part I are imported" passage in §10,
including the correct concession that Appendix B is *not* among them; M1 (§5's false $o(1)$
justification) — now explicitly retracted in "What that choice does not buy"; M2 (Lemma 3.2's
statement false as written) — now correctly stated for $\widehat A_\chi$ with the $\Ghat_\chi$
passage charged in Step 4 and again in §5; M4 ((R1)–(R4) collision) — now the (W1)–(W4)
relabelling with an explicit note; M5 ($\mathcal E_1$ overloaded) — now the disambiguating note
in Lemma 4.1; M6, M7, M8, M9 — all addressed; m1 (weaker/stronger smoothness), m4 (the dropped
$2/3$ in the crossover criterion, now $12\pi$ and verified correct), m8 (two vs four residue
classes, now "at most four"), m9 (case (i) one $\log X$ short, now $(\log X)^3$), m16 (A8 at
$\varepsilon_0=0.5$ not reproducing — it now reproduces to five digits).

That is a genuinely high repair rate, and it is why my C-1 matters: the repair pass has been
effective everywhere except in the one place where a *new* paragraph had to be reconciled with
an *old* accounting.

**Carried over unfixed:** v17's m10 (Theorem 1.1 / Corollary 1.1 both exist) = my NIT-1;
v17's m18 (bibliography hygiene) = my m-11, partially improved but twelve entries are still
uncited; v17's m12 (A8's buffer coefficient bookkeeping) is adjacent to my m-5, though not the
same objection.

**Not re-checked by me:** the Lean identifier audit (v17 verified 39 of 40 declarations exist
in `lean/ZetaGap/ZetaGap/*.lean`, plus the Mathlib attribution). I took that as still holding
and did not re-run it; if the reversal batch touched any `\texttt{}`-cited identifier it should
be re-run before submission.

**Genuinely new in this read:** C-1, M-1, M-2, M-3, M-4, m-1, m-2, m-3, m-12. Of these, C-1,
m-2 and the (G1)/B.5 mis-location (m-6) are demonstrably products of the last edit batch
(`c0ac03f`, "Reverse audit applied"); the others predate it and were simply not caught.

---

### Appendix: recomputations performed

| # | claim | location | verdict |
| --- | --- | --- | --- |
| 1 | $I_b = 7.0299\cdot10^{-3}$ | §1 | ✓ $7.029858\cdot10^{-3}$ |
| 2 | $C_\varrho \le 2.6\cdot10^4$, $C_\varrho^2 = 6.56\cdot10^8$ | L3.3, C3.5 | ✓ $25609.8$, $6.5586\cdot10^8$ |
| 3 | A7 roots $10^{77.14}$, $10^{169.45}$ | §1 table | ✓ $10^{77.1355}$, $10^{169.4467}$ |
| 4 | A8 root $10^{913.64}$ at $\varepsilon_0=0.5$ | §1 table | ✓ $10^{913.6382}$ |
| 5 | binding-condition assignments (A8 / A7 / A7) | §1 table | ✓ all three |
| 6 | crossovers $10^{3.966}, 10^{86.721}, 10^{92990.6}$ | §1 | ✓ $10^{3.9656}, 10^{86.7207}, 10^{92990.596}$ |
| 7 | $\varepsilon_0^\ast = 1.509810\ldots$; band $[7.06, 32.18]$; $10^{13.98}$ | B.4 | ✓ $1.5098103$; $[7.0555, 32.1790]$; $10^{13.975}$ |
| 8 | $H_2(\lambda)=1-1/(3\lambda^2)$, $H_2(1)=2/3$, $H_2(2)=11/12$ | §9 | ✓ closed form re-derived |
| 9 | $(9-\sqrt{69})/2 = 0.3467$; $2-9/16-4/3 = 0.104$; vacuous at $D_0/T=1/6$ | §1, §5 | ✓ all three |
| 10 | $H\ge0.5$ at $10^{93.5}$; $H\ge2/3-0.01$ at $1.7276\cdot10^{29}$ | §1 | ✓ $10^{93.527}$; exact |
| 11 | $H\ge0.6044$ at $10^{81900}$ | §1 | ✗ exact is $10^{81904.13}$ (m-3) |
| 12 | eight $m^2\equiv\pm1$ instances, $q<400$; four examples | L4.4 | ✓ exactly eight, all four |
| 13 | Lemma F constants $0.478/0.229/0.385/0.148$ | B.2(iv) | ✓ all four, correctly rounded up |
| 14 | HLS $15.9191$, $15.6589$, opt. $15.7103$ @ $0.202733$, $7.829$ | App. C | ✓ $15.91909$, $15.65880$, $15.71044$ @ $0.20274$, $7.8294$ |
| 15 | $\psi(1/4) > -4.23$; $\sum_{n\le x}\Lambda(n)/n \le \log x+2$; $4e^{2/3}\le8$; $e^{e^9}\approx10^{3519}$; $e^{e^2}>1617$ | B.3, L3.4, C3.5 | ✓ all five |
| 16 | $\max_t (2/t)^k e^{-2/(9t)} = k!(3k)^k e^{-k}$ | A.1 | ✗ is $(9k)^k e^{-k}$ (m-1) |
