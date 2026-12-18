# Phase 0 — verify-at-source pass on the external citations

Date: 4 September 2026. Target: `latex/family-theorem.tex`, version 2.4.2.

Method. Each claim was located in the tex by grep, the source was then
obtained and read: arXiv PDFs by `curl` (CLLR 1211.6725, Sono 2105.07422,
CIS 1105.1177, Dickinson 2211.06264, Wu 1802.09704, CCLM 1406.5462),
Rosser–Schoenfeld from Project Euclid, Montgomery BAMS 1978 from ams.org,
Montgomery–Vaughan *The large sieve* (Mathematika 20) from the Michigan
Deep Blue repository, Bombieri from bdim.eu, AF26 and the Anthropic
companion from the local `external-review/` copies, the Lean repository
from the GitHub API. Bibliographic data were re-resolved through
Crossref. Three sources could not be reached in full text and are marked:
Gallagher, Mathematika 14 (paywalled), Iwaniec–Kowalski (book; only its
own front matter and table of contents were obtainable), Montgomery–Vaughan
MNT I (book), Özlük, JNT 59 (paywalled), Bauer, Acta Arith. 93 (host
behind a bot check).

Verdicts: VERIFIED = statement, numbering and attribution all correct.
DISCREPANCY = something differs; the correction is stated.
UNVERIFIABLE = source not obtainable; what was tried is stated.

---

## 1. `\cite[Lemma~9]{CLLR}`, Lemma 5, and the 11/12 — VERIFIED

Tex, l. 2170–2171: "exactly the Özlük–CLLR function $1 - 1/(3\alpha^2)$
(`\cite[Lemma~9]{CLLR}`, whose ancestor is `\cite{Ozluk}`)"; l. 2299:
"Lemma~5 of `\cite{CLLR}` is RH-strength as stated"; l. 129, 2225, 2185:
"CLLR's GRH-conditional 11/12", "target 11/12".

Source: arXiv:1211.6725v2 (14 Feb 2013), the version of record for
Q. J. Math. 65 (2014), 63–87.

Lemma 9 (§5, "Proof of Theorem 1", p. 17):

> "Lemma 9. Assume GRH. If $1 < \alpha < 2$ is fixed, and the function
> $\Phi$ satisfies $\Phi(x) = \Phi(x^{-1})$, then [the pair sum]
> $\sim 1 + \frac{1}{3\alpha^2}$."

Lemma 9 states $1 + 1/(3\alpha^2)$; the simple-zero proportion
$1 - 1/(3\alpha^2)$ is $2$ minus it, obtained inside the proof of
Theorem 1 on the following page ("$\sum_{\gamma_\chi \text{ simple}}
|\hat\Phi|^2 \ge 2\sum_{\gamma_\chi}|\hat\Phi|^2 - \sum_{\gamma_\chi,
\gamma'_\chi}(\dots)$", then "$\le (\frac{13}{12} + \varepsilon)
N_\Phi(Q)$" at $\alpha = 2 - \delta$). The tex's own display defines
$H_2(\lambda) := 2 - m_F(\lambda)$, so the "$2$ minus" is already
explicit in the article; no correction needed, but the citation is to the
lemma whose value is $1 + 1/(3\alpha^2)$.

Theorem 1 (p. 3):

> "Theorem 1. Assume GRH. The proportion of simple zeros of all primitive
> Dirichlet $L$-functions is greater than or equal to $\frac{11}{12}$"

11/12 confirmed; the abstract rounds it to "91%". Endpoints check:
$1 - 1/(3\cdot 4) = 11/12$, $1 - 1/3 = 2/3$.

Lemma 5 (p. 6) is

> "Lemma 5. For $|\Re(z)| \le \varepsilon$ and $\Re(s) < 0$, we have
> $\sum_p \frac{\log p\,\Phi(p/X)}{p^{1/2+z}} B_{-s}(p)R_{-s}(p) =
> \hat\Phi(\tfrac12 - z)X^{1/2-z} + O(X^{2\varepsilon}\log(2+|z|))$"

and its proof (p. 6–7) shifts the contour of $-\frac{\zeta'}{\zeta}(\frac12
+ z + w)$ to $\Re w = 2\varepsilon$, which needs $\zeta$ zero-free in
$\Re > 1/2$; the paper's blanket "Throughout this paper GRH is assumed"
(p. 1) covers it. The article's "RH-strength as stated" is correct.

Bibliographic data: Crossref 10.1093/qmath/hat008 — Chandee, Lee, Liu,
Radziwiłł, *Simple zeros of primitive Dirichlet L-functions and the
asymptotic large sieve*, The Quarterly Journal of Mathematics **65**
(2014), no. 1, 63–87. Matches the bib entry.

## 2. `\cite{Ozluk}` — VERIFIED (bibliographic), PARTIAL at the primary

Bibliographic data verified against CLLR's own reference list, p. 20:

> "[11] A.E. Özlük, On the q-analogue of the pair correlation conjecture,
> J. Number Theory, 59 (1996), no. 2, 319–351."

Identical to the bib entry (the article omits the issue number, harmless).

Content. The JNT article itself is paywalled (ScienceDirect
S0022314X96901018 returns 403; no open copy found). CLLR §6, p. 18–19,
states Özlük's result verbatim:

> "Özlük proves that $\sum_{q\le Q}\frac{1}{\varphi(q)}\sum_{\chi (\mathrm{mod}\ q)}
> \sum_{\gamma_\chi \text{ simple}} |\hat\Phi(i\gamma_\chi)|^2 \gtrsim
> \frac{11}{12}\frac{Q\log Q}{2\pi}\int_{-\infty}^{\infty}|\hat\Phi(ix)|^2dx$."

So the 11/12 (= the $\alpha = 2$ value of $1 - 1/(3\alpha^2)$) is Özlük's,
and the "ancestor" attribution is sound. Caveat worth carrying: CLLR's
§6 is titled "Discussion of Özlük's result" and exists to explain "why
heuristically one expects Özlük's result to provide a proportion of **at
most 86%** simple zeros" — Özlük averages over all characters, so his
11/12 in that normalisation is not an 11/12 *proportion*. The article does
not claim otherwise (it attributes only the function), but any sentence
that read "Özlük's 11/12 proportion" would be wrong.

## 3. `\cite[Thm.~6/12/15]{RS62}` — VERIFIED (all three)

Source: Rosser–Schoenfeld, *Approximate formulas for some functions of
prime numbers*, Illinois J. Math. 6 (1962), 64–94, Project Euclid scan
(OCR; minus signs are lost by the OCR and were recovered from the
constants table).

**Thm 6** (§3, p. 70), used at tex l. 2517:

> "THEOREM 6. We have (3.21) $\log x - E - 1/(2\log x) < \sum_{p\le x}
> (\log p)/p$ for $1 < x$, (3.22) $\sum_{p\le x}(\log p)/p < \log x - E +
> 1/(2\log x)$ for $319 \le x$."

with $E$ defined at (2.8) as $E = C + \sum_{n\ge 2}\sum_p (\log p)/p^n$ and
tabulated at (2.11) as $E = 1.33258\,22757\,33221$. Hence the prime-power
tail is $E - \gamma = 0.7553666\ldots < 0.7554$ — exactly the constant the
tex uses — and for $x \ge 319$,
$\sum_{n\le x}\Lambda(n)/n < \log x - \gamma + 1/(2\log 319) < \log x$,
so $\le \log x + 2$ holds with room; the tex's "range $x < 319$ by direct
evaluation" is the right and only remaining case. Theorem number and
threshold 319 both correct.

**Thm 12** (§3, p. 71), used at tex l. 2870:

> "THEOREM 12. The quotient $\psi(x)/x$ takes its maximum at $x = 113$, and
> (3.35) $\psi(x) < 1.03883\,x$ for $0 < x$."

Verbatim match with the tex, including the maximiser 113 and the constant
1.03883.

**Thm 15** (§3, pp. 71–72), used at tex l. 3136:

> "THEOREM 15. For $2 \le n$, (3.40) $1 + 1/(n-1) \le n/\varphi(n)$; also
> for $3 \le n$, (3.41) $n/\varphi(n) < e^{C}\log\log n + 5/(2\log\log n)$
> except when $n = 223092870 = 2\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17
> \cdot19\cdot23$, in which case (3.42) $n/\varphi(n) < e^{C}\log\log n +
> 2.50637/\log\log n$."

The constant 2.50637 is the exceptional-case constant of (3.42); since
$5/2 < 2.50637$, the form the tex quotes ($n/\varphi(n) < e^\gamma\log\log
n + 2.50637/\log\log n$ for $n \ge 3$) is the standard uniform corollary of
Theorem 15 and is correct as cited. Note the tex's $C_0 = e^\gamma + o(1)
\le 2$ needs $\log\log 4\kappa \ge 3.39$ (i.e. $4\kappa \gtrsim e^{29.5}$);
the tex says "in our range", which is the honest qualification.

The bib entry's own note ("Cited for Thms. 6, 12 and 15; statements
verified against the paper") is confirmed.

## 4. Montgomery–Vaughan and the sharp additive large sieve — DISCREPANCY

Two separate claims sit here.

**(a) The weighted Hilbert inequality, tex l. 2903–2906.** The tex writes
"The weighted bilinear Hilbert inequality of Montgomery–Vaughan
(*Hilbert's inequality*, J. London Math. Soc. (2) 8 (1974), Theorem 2 …)"
for the two-sequence form $|\sum_{r\ne s} x_r z_s/(\lambda_r-\lambda_s)|
\le \frac{3\pi}{2}(\sum|x_r|^2/\delta_r)^{1/2}(\sum|z_s|^2/\delta_s)^{1/2}$.
J. LMS is paywalled; the theorem *number* could not be checked at the
primary. Content and constant are confirmed from three independent places:

- AF26 (local PDF, p. 5), whose Lemma 2.2 the tex imports, states exactly
  this bilinear inequality and then says: "Proof. **For $z = x$ this is the
  weighted Hilbert inequality of [MV74, Theorem 2]**; see also [Mon94,
  Ch. 7]. In general, with $H_{rs} := i/(\lambda_r-\lambda_s)$ … " — i.e.
  MV74 Theorem 2 is the *Hermitian* ($z = x$) case, and the bilinear form
  is a short extra argument.
- Rodgers, arXiv:2608.12315, p. 1: "The weighted version of Hilbert's
  inequality due to Montgomery and Vaughan [8] states … $\le C\sum
  |w_m|^2/\delta_m$ … In [8], Montgomery and Vaughan proved this inequality
  with $C = 3\pi/2$."
- Montgomery–Vaughan, *The large sieve*, Mathematika 20 (1973), p. 122,
  Lemma 2 (which the paper identifies as "Theorem 1 of Montgomery and
  Vaughan [20]", [20] being the J. LMS paper) carries both the uniform
  $\delta^{-1}$ and the weighted $\tfrac32\delta_r^{-1}$ csc-forms.

Correction (minor): as stated, MV74 Theorem 2 gives the case $z = x$; the
bilinear two-sequence inequality is a consequence, not the theorem. The
safest phrasing is the one AF26 uses.

**(b) The sharp additive large sieve, tex l. 3068–3072 and remark (iv),
l. 3113–3122 — DISCREPANCY.** The tex displays

> "The *sharp* additive large sieve — Selberg; Montgomery–Vaughan,
> *Hilbert's inequality*, J. LMS 1974: $\sum_r|\sum_{M<n\le M+N}b_ne(nt_r)|^2
> \le (N - 1 + \delta^{-1})\sum|b_n|^2$, constant exactly 1"

Both halves of that attribution are wrong.

1. The Montgomery–Vaughan large sieve is in **Montgomery–Vaughan, *The
   large sieve*, Mathematika 20 (1973), 119–134, Theorem 1**, not in
   *Hilbert's inequality*. Verbatim (p. 119):

   > "THEOREM 1. Let $S(x)$ and $\delta$ be as in (1.1) and (1.3),
   > respectively. Then $\sum_{r=1}^{R}|S(x_r)|^2 \le (N + \delta^{-1})
   > \sum_{M+1}^{M+N}|a_n|^2$."

2. **Their constant is $N + \delta^{-1}$, not $N - 1 + \delta^{-1}$.** The
   $-1$ is Selberg's. Montgomery, *The analytic principle of the large
   sieve*, Bull. AMS 84 (1978), §7, p. 559:

   > "THEOREM 3 (SELBERG). The large sieve is valid with $A = N - 1 +
   > \delta^{-1}$."

   (Same page carries Paul Cohen's alternative derivation and the equality
   case.) Jameson's survey notes state the history in the same order:
   Davenport–Halberstam 1966 weaker; "The constant was improved to
   $N + 1/\delta$ by Montgomery and Vaughan [MV1] in 1973. The $-1$ was
   contributed by Selberg (unpublished), using a different method."

   MV73 themselves note only that the $-1$ is out of reach of their proof:
   "Bombieri and Davenport [3] have given examples in which
   $A(N,\delta) = N + \delta^{-1} - 1$, so that (1.4) is extremely sharp."

   The tex's remark (iv) already half-flags this ("whether Montgomery–Vaughan
   1974 itself yields the $N-1$ is a citation nuance"), but the Step-2
   display asserts the $N-1$ form as MV74's. Since remark (iv) also states
   that "the clean constant 16 *requires* $N - 1 + \delta^{-1}$", the
   attribution matters.

Correct citation for the display: *Selberg (unpublished); see Montgomery,
Bull. AMS **84** (1978), Theorem 3, and Iwaniec–Kowalski Thm. 7.7.* If
Montgomery–Vaughan is to be named alongside, it must be **Mathematika 20
(1973), 119–134, Theorem 1**, and with the constant $N + \delta^{-1}$.

Bibliographic data verified: Crossref 10.1112/jlms/s2-8.1.73 (Montgomery
& Vaughan, *Hilbert's Inequality*, J. London Math. Soc. s2-8 (1974),
73–82 — matches the tex) and 10.1112/S0025579300004708 (*The large sieve*,
Mathematika 20 (1973), 119–134).

## 5. Gallagher, Mathematika 14 (1967), Lemma 1 — PARTIAL / UNVERIFIABLE at the primary

Tex, remark (iii), l. 3109–3111: "Step 1 is Gallagher (Mathematika 14
(1967), Lemma 1) with the window optimized instead of his $h = 1/(2T_0)$".

Bibliographic data VERIFIED: Crossref 10.1112/S0025579300007968 —
Gallagher, *The large sieve*, Mathematika **14** (1967), 14–20.

Content: the paper is behind Cambridge/Wiley paywalls; the Deep Blue and
matwbn routes served other volumes or bot-checks; no open copy found. From
a source that quotes it directly, Coppola–Laporta, *A modified Gallagher's
Lemma*, arXiv:1301.0008, p. 1:

> "Gallagher's Lemma (see [Ga], Lemma 1) is a well-known general mean value
> estimate for series of the type $S(t) = \sum_\nu c(\nu)e(\nu t)$ … it
> states that, if $S(t)$ is absolutely convergent and $\delta = \theta/T$
> with $\theta \in (0,1)$, then
> $\int_{-T}^{T}|S(t)|^2dt \ll_\theta \delta^{-2}\int_{\mathbb R}
> |\sum_{x<\nu\le x+\delta}c(\nu)|^2 dx$."

So "Lemma 1 is the window-smoothing lemma" is CORRECT. The specific
normalisation the tex ascribes to Gallagher ("his $h = 1/(2T_0)$") could
not be checked. Caution: in the quoted form the window parameter $\delta$
is the *length* of the interval $(x, x+\delta]$, while the tex's $h$ is a
*half*-width ($|\nu_n - x| \le h$, length $2h$); if Gallagher's classical
value is $\delta = 1/(2T)$ then his half-width is $1/(4T_0)$, not
$1/(2T_0)$. Nothing downstream depends on it — the tex derives its own
constant — but the parenthetical should either be checked at the source or
softened to "with the window optimized instead of Gallagher's fixed
$\delta \asymp 1/T_0$".

## 6. Iwaniec–Kowalski Thms 7.7 / 7.13 / 7.17 / 5.24, and MV MNT I Thm 14.5 — UNVERIFIABLE (structurally consistent)

The book is not obtainable: AMS is paywalled; the one publicly indexed PDF
(unina2.on-line.it) is 198 KB / 6 pages — the front matter only; archive.org
holds a lending copy (`analyticnumberth0000iwan`) whose search-inside and
full-text endpoints refuse service.

What the front matter *does* give is the book's own table of contents, and
it is consistent with every cited number:

> "Chapter 5. Classical Analytic Theory of L-functions … §5.3. Counting
> zeros of L-functions 101 … §5.9. The Riemann zeta function and Dirichlet
> L-functions 119"
> "Chapter 7. Bilinear Forms and the Large Sieve … §7.4. Additive large
> sieve inequalities 175 §7.5. Multiplicative large sieve inequality 179 …
> §7.6. Panorama of the large sieve inequalities 183"

IK numbers theorems sequentially within a chapter, so Thm 7.7 falling in
§7.4 (additive), Thm 7.13 in §7.5 (multiplicative, which is where the
Gauss-sum reduction lives), Thm 7.17 in §7.6 ("Panorama", the section that
quotes results with $\ll$), and Thm 5.24 in §5.9 (Dirichlet-L specialisation
of §5.3's zero counting) are all consistent with the claimed contents. That
is corroboration of placement, not verification of statements.

Montgomery–Vaughan, *Multiplicative Number Theory I*, Thm 14.5 (tex l. 1043,
via the repository draft's Appendix B.4): Chapter 14 of MNT I is confirmed to
be titled "Zeros" (Cambridge Core chapter listing), but the theorem statement
could not be obtained. UNVERIFIABLE.

Recommendation: these four IK numbers and the MNT number should be checked
against a physical or licensed copy before the submission edition; they are
the largest remaining unchecked block in the bibliography.

## 7. `\cite{Bom00}` — VERIFIED

Tex l. 685: "that the negative index of a truncation of Weil's quadratic
functional counts the off-line zero pairs is Bombieri's `\cite{Bom00}`".

Bibliographic record (eudml.org/doc/252338, and the paper's own title page
via bdim.eu): Enrico Bombieri, *Remarks on Weil's quadratic functional in the
theory of prime numbers, I*, Atti Accad. Naz. Lincei Cl. Sci. Fis. Mat.
Natur. Rend. Lincei (9) Mat. Appl. **11** (2000), no. 3, 183–233. Exact match
with the bib entry, eudml id included.

Abstract, p. 183:

> "In particular, if the Riemann Hypothesis is false but only with finitely
> many non-trivial zeros off the critical line we show that the number of
> negative eigenvalues is precisely one-half of the number of zeros failing to
> [satisfy it]"

and the theorem itself, §8 "The eigenvalues of finite approximations", p. 213:

> "Theorem 8. The number of negative eigenvalues of the matrix
> $H(\Gamma; t)$ equals the number of distinct complex conjugate pairs
> $(\gamma, \bar\gamma)$ in $\Gamma$."

The attribution is exact.

## 8. Sono 60.44%, CIS 56%, and the window hypothesis — DISCREPANCY (window)

**Percentages: VERIFIED.**

Sono, arXiv:2105.07422v3, p. 2:

> "Theorem 1.1. For $(\log Q)^2 \le T \le (\log Q)^A$, we have
> $N_0'(T,Q) \ge 0.6044\,N(T,Q)$, (1.10) and $N_0(T,Q) \ge 0.6107\,N(T,Q)$"

with $N_0'$ the simple critical zeros. 60.44% confirmed, and it is the
simple-and-on-line figure.

CIS, arXiv:1105.1177v1, p. 2:

> "Theorem 1. For $Q$ and $T$ with $(\log Q)^6 \le T \le (\log Q)^A$ we have
> (1.5) $N_0'(T,Q) \ge \frac{14}{25}N(T,Q)$, where $A \ge 6$ is any constant"

$14/25 = 56\%$, and $N_0'$ is defined on p. 1 as the count of *simple* zeros
on the line. 56% confirmed.

**Window hypothesis: DISCREPANCY.** Tex l. 627 says the comparison class's
window hypothesis is "$(\log Q)^6 \le T \le (\log Q)^A$", where the
comparison class is defined at l. 129–131 as CIS *and* Sono jointly. That
exponent 6 is CIS's alone. Sono's Theorem 1.1 runs from $(\log Q)^2$; Sono
explicitly contrasts the two on p. 1–2 ("Conrey, Iwaniec and Soundararajan
[4] proved that for $Q$ and $T$ with $(\log Q)^6 \le T \le (\log Q)^A$ …").

Correction: the class's window hypotheses are $(\log Q)^6 \le T \le
(\log Q)^A$ (CIS) and $(\log Q)^2 \le T \le (\log Q)^A$ (Sono). Note this
cuts against the sentence it sits in — the article's own range is
$(\log q)^{2+\varepsilon} \le T \le (\log q)^A$, so the honest comparison is
that Sono's lower endpoint is *the same exponent 2*, not a weaker $6$. The
sentence should name whichever it means, or say "$(\log Q)^2$ to
$(\log Q)^6$ at the bottom, $(\log Q)^A$ at the top".

## 9. Dickinson 38.2%, Bauer, Wu — VERIFIED (Bauer at one remove)

**Dickinson, arXiv:2211.06264v1 — VERIFIED on every element.** p. 3:

> "Let $N_0(T,\chi)$ denote the number of these zeros that are simple with
> $\beta = 1/2$. Theorem 1.4. Define $N(T,q) = \frac{1}{\varphi^*(q)}
> \sum^*_{\chi (\mathrm{mod}\ q)}N(T,\chi)$, and $N_0(T,q) = \dots$"
> "Corollary 1.1. $\liminf_{qT\to\infty}\frac{N_0(T,q)}{N(T,q)} \ge 0.382$."
> "In comparison, our result is uniform in $q$ and $t$, and does not require
> averaging over $q \le Q$."

Simple-and-on-line ✓, averaged over primitive $\chi$ mod a single $q$ ✓,
uniform in $q$ ✓, 38.2% ✓. Hypothesis: Theorem 1.4 rests on Theorem 1.3,
which inherits Theorem 1.2's standing assumption (p. 2): "Theorem 1.2. Let
$q$ be a positive integer with $T \gg q^{\epsilon}$." — the tex's
"$T \gg q^{\varepsilon}$" ✓. Bibliographic data: Crossref 10.1112/mtk.12239,
Mathematika **70** (2024), no. 1 — matches "e12239".

**Wu 2019 — VERIFIED.** arXiv:1802.09704v2, p. 3:

> "Theorem 1.1. Let $\chi$ be a primitive Dirichlet character (mod $q$) with
> $\log q = o(\log T)$ …"

and p. 7: "Theorem 1.2. We have, for any Dirichlet character $\chi$,
$\kappa(\chi) > .4172$ and $\kappa^*(\chi) > .4074$ for sufficiently large
$T$ with $\log q = o(\log T)$." $\log q = o(\log T) \iff q \le T^{o(1)}$ ✓.
Bibliographic: Math. Z. **293** (2019), 825–865 (Crossref) ✓.

**Bauer 2000 — VERIFIED at one remove.** Bibliographic data confirmed
(Crossref 10.4064/aa-93-1-37-52 and eudml.org/doc/207398: Peter J. Bauer,
*Zeros of Dirichlet L-series on the critical line*, Acta Arithmetica **93**
(2000), no. 1, 37–52 — matches the bib). The full text (matwbn.icm.edu.pl
`aa9313.pdf`) is behind an Anubis bot check that neither curl nor WebFetch
could pass. The hypothesis is confirmed from a published source that states
Bauer's result: Wu, Math. Z. 293 (2019), p. 6,

> "$\kappa(\chi) > .365815$ and $\kappa^*(\chi) > .356269$ for sufficiently
> large $T$ with $q = o(\log T)$."

$q = o(\log T)$ is height exponential in $q$ ✓, matching the tex's "Bauer
2000: $T$ exponential in $q$" and `literature-fixed-modulus.md` line 74. The
repository's earlier reading of Bauer's Theorem 1 stands unchallenged; a
direct read of the Acta Arith. PDF remains outstanding.

## 10. `\cite{CCLM17}` Cor. 14 — VERIFIED (with one wording caution)

The bib entry gives no arXiv number; the paper is arXiv:1406.5462 (Crossref
10.1515/crelle-2014-0078, J. reine angew. Math. **2017**, no. 725, 143–182 —
matches the bib). Corollary 14 exists, in §3.5 "The one-delta problem":

> "3.5. The one-delta problem. Our methods can also be used to recover the
> original result of Montgomery and Taylor [36] concerning the optimal
> majorant for the delta function with respect to the pair correlation
> measure. …
> Corollary 14 (cf. [36]). Let $R$ be a nonnegative admissible function such
> that $R(0) \ge 1$. Then $M(R) \ge \frac{1}{K(0,0)} = 2^{-1/2}\cot 2^{-1/2}
> - \frac12 = 0.3274992\ldots$ (3.19). Equality in (3.19) is attained if and
> only if [the Montgomery–Taylor function]."

The routing claim is also verified: AF26, p. 2, "this is optimal [CCLM17,
Cor. 14]", and AF26 §7.2 and Lemma 5.6 ("Window constant") both exist. So
"cited here only through `\cite[Lemma~5.6 and §7.2]{AF26}`" is accurate.

Caution on wording only: Corollary 14 is an extremal-majorant optimality
statement (the "one-delta problem"), so "optimality of the Montgomery–Taylor
window among windows" is a paraphrase; the object optimised is the majorant,
and its extremiser is the Montgomery–Taylor function. The tex's own l. 3457
already says CCLM17 "optimise a different object", which is consistent.

## 11. The Anthropic companion volume — VERIFIED (all page references and quotes)

Local copy `external-review/anthropic-companion-how-found.pdf`, 95 pages.
Page convention: the article cites **printed** page numbers; printed page
$n$ = PDF page $n+1$. All references check out.

Front matter, PDF p. 1 (unnumbered):

> "This volume is Claude's account of two of its own research runs … **no
> text in it was written or edited by a human.** The mathematics in this
> volume specifically (the runs' working as it was logged, including
> intermediate claims) **has not been independently verified**; this caveat
> concerns this volume only, not the accompanying paper."

Both statements attributed at tex l. 2092–2094 ✓ (and the article's "its
mathematics" correctly scopes to the volume, matching the source's own
restriction).

**p. 4** (PDF 5), for the control cases: "a demand for a control case on
which the Riemann Hypothesis is known to fail — an Epstein zeta function of
class number two, the Davenport–Heilbronn function, a Beurling prime system
with a planted off-line zero, a fake Weil polynomial" ✓ ("in nearly every
brief").

**p. 10** (PDF 11): "Within ten minutes it had launched three blind hostile
referees, forbidden to read one another, each assigned one joint and each
handed a worked plan of attack" ✓.

**p. 11** (PDF 12): "A re-derivation agent, forbidden to read E2's proof,
re-proved the prime-side asymptotics from scratch with error terms" ✓; "A
cold-read referee allowed to see only that draft later recommended acceptance
after minor revision" ✓.

**p. 12** (PDF 13): "launched a hostile referee X on the lemma … and launched
a referee Y to re-prove the lemma blind from its bare statement before reading
anything" ✓ ("two further AI referees on the two-thirds lemma"); and

> "X … gave the soberest number in the record: lemma at least 0.99, but
> '$\ge \frac{2}{3}$ unconditionally' overall about 0.4, everything
> extraordinary now resting on the unexamined prime-side background."

✓ for tex l. 2104–2108. Minor wording point: the article puts the phrase in
quotation marks as "at least two thirds unconditionally"; the source writes
"$\ge \frac{2}{3}$ unconditionally". Prose-rendering of a symbol, not a
misquotation, but the quotes make it look verbatim.

**p. 45** (PDF 46), for the Montgomery–Vaughan step:

> "OFF $= O(L^2\sum_{n\le X}\Lambda(n)^2) = O(L^3X)$, OFF/DIAG $= O(X/T) =
> O(T^{\lambda-1}) \to 0$ ($\lambda < 1$). At $\lambda = 1$ exactly, where
> $X/T = 1/2\pi$, I waver — 'hmm; SAFE STATEMENT: for every fixed lambda < 1,
> OFF = o(DIAG); the bound at lambda $\to 1^-$ is then a limit'"

**p. 48** (PDF 49), the quoted clause verbatim:

> "(3) The Montgomery–Vaughan step at $\lambda = 1$ exactly: OFF/DIAG $=
> O(1/L)$ with a crude explicit constant $\sim 36/L$; **for a clean statement
> take $\lambda < 1$ fixed and let $\lambda \to 1$.**"

Both pages support tex l. 1617–1621 exactly, including the $O(1/L)$ ✓.

**"not pursued and not checked here"**, p. 79 (PDF 80):

> "so — from memory, **not pursued and not checked here** —
> Montgomery–Taylor/Cheer–Goldston-type kernels (RH-simple $0.6725\ldots$)
> would transfer verbatim if their prime-side evaluation were available for
> the Gabor realisation. The sibling's report says the admissible
> pair-correlation kernels are exactly $|\mathcal{F}\!T\,w|^2$ with
> $w \ge 0$, a restriction relative to Montgomery–Taylor, so on that route
> $2/3$ improves to roughly $0.67$ at best."

Verbatim support for the whole kernel-class caveat at tex l. 152–157,
including the $|\hat w|^2$, $w\ge 0$ class and the 0.6725 ✓.

## 12. External repository facts — VERIFIED (one naming note)

**`zeta-23-lean`.** `https://api.github.com/repos/anthropics/zeta-23-lean`
resolves — the repository has been **renamed to `anthropics/formal-math`**;
GitHub's permanent redirect keeps the cited URL working, and the repository's
own README still prints "Repository: <https://github.com/anthropics/zeta-23-lean>".
No correction is required, but a reader following the link now lands on
`formal-math`; worth a parenthetical if the submission edition wants the
current name.

At tag `v1.0`:

- `lean-toolchain` = `leanprover/lean4:v4.33.0-rc2` ✓ (tex "toolchain v4.33.0-rc2")
- `lake-manifest.json`: `mathlib` rev `51e6992efd06126df61a496bebf8f49482a4e129`,
  inputRev pinned to the same ✓ (tex "Mathlib `51e6992efd06`")
- README: "a complete, `sorry`-free Lean 4 / Mathlib formalization … the
  top-level theorems have no hypotheses, the repository declares no axioms,
  and `#print axioms` on each headline theorem reports only Lean's three
  standard axioms `propext`, `Classical.choice`, `Quot.sound`." ✓ — exactly
  the tex footnote at l. 2034–2038.

**AF26 dates.** arXiv abs page, submission history: "[v1] Thu, 13 Aug 2026
17:44:42 UTC (24 KB)" ✓ ("submitted 13 August 2026"); the local PDF's stamp
reads "arXiv:2608.13637v1 [math.NT] 13 Aug 2026" and its title-page date line
reads "Date: August 17, 2026." ✓ ("title page dated August 17, 2026"). Both
claims correct.

Two notes, neither a correction to the cited facts: (i) a **v2** now exists
(Wed, 19 Aug 2026 18:17:52 UTC, 31 KB); the local repository copy and the
bib's `external-review/alpoge-furman-2608.13637.pdf` are v1. (ii) the arXiv
metadata *title* is the short form ("More than two thirds of the zeta zeros
are simple and on the critical line"), which the bib calls the running head
while giving the long PDF title as the main title — accurate as to the PDF,
but a reader searching arXiv sees the short one first.

---

## Summary table

| Item | Verdict |
|---|---|
| 1. CLLR Lemma 9 / Lemma 5 / 11/12 | VERIFIED |
| 2. Özlük, JNT 59 (1996) 319–351 | VERIFIED (bibliographic); content at one remove (CLLR §6) |
| 3. Rosser–Schoenfeld Thms 6, 12, 15 | VERIFIED |
| 4. MV74 Thm 2 / sharp additive large sieve | DISCREPANCY |
| 5. Gallagher, Mathematika 14, Lemma 1 | PARTIAL — lemma confirmed, "$h=1/(2T_0)$" UNVERIFIABLE |
| 6. IK Thms 7.7, 7.13, 7.17, 5.24; MNT I Thm 14.5 | UNVERIFIABLE (placement consistent with IK's own TOC) |
| 7. Bombieri, Rend. Lincei 11 (2000) | VERIFIED |
| 8. Sono 60.44% / CIS 56% / window | VERIFIED (percentages); DISCREPANCY (window) |
| 9. Dickinson / Bauer / Wu hypotheses | VERIFIED (Bauer at one remove) |
| 10. CCLM17 Cor. 14 | VERIFIED |
| 11. Anthropic companion pages and quotes | VERIFIED |
| 12. zeta-23-lean; AF26 dates | VERIFIED (repo renamed to anthropics/formal-math) |

---

## Adjudication (coordinator, 2026-09-04 23:49)

Every discrepancy re-checked against the quotes above; verdicts and the
edits queued for 2.4.4:

- **Item 1** — VERIFIED, one wording correction: CLLR's Lemma 9 evaluates
  the pair sum to 1 + 1/(3α²); the proportion 1 − 1/(3α²) is 2 minus it,
  obtained in the proof of their Theorem 1. The citation becomes
  "\cite[Lemma~9 and the proof of Thm.~1]{CLLR}".
- **Item 4(a)** — accepted: MV74 Theorem 2 is the Hermitian (z = x) case;
  the bilinear form follows as in AF26 Lemma 2.2. The sentence in B.7 is
  rephrased to say so.
- **Item 4(b)** — DISCREPANCY CONFIRMED (Montgomery–Vaughan, Mathematika 20
  (1973), Theorem 1, quoted verbatim with N + δ⁻¹; Montgomery, Bull. AMS 84
  (1978), Theorem 3 (Selberg), quoted verbatim with N − 1 + δ⁻¹). Appendix
  C's Step-2 display, remark (iii) and remark (iv) are rewritten: the sharp
  form is Selberg's, cited through Montgomery 1978 Theorem 3 and
  Iwaniec–Kowalski Theorem 7.7; Montgomery–Vaughan is cited for
  N + δ⁻¹ (Mathematika 1973, Theorem 1), not for the sharp form and not
  through the Hilbert-inequality paper.
- **Item 5** — accepted; the parenthetical "his h = 1/(2T₀)" is softened to
  "Gallagher fixes the window at the scale 1/T₀" (nothing downstream
  depends on it).
- **Item 6** — UNVERIFIED at the primary (books). The theorem numbers of
  Iwaniec–Kowalski (5.24, 7.7, 7.13, 7.17) and Montgomery–Vaughan MNT I
  (14.5) stay as printed and go on the verify-before-submission list in
  PLAN-HUMAN; a library copy settles them in minutes.
- **Item 8** — DISCREPANCY CONFIRMED (Sono, Theorem 1.1, quoted: (log Q)² ≤
  T ≤ (log Q)^A; CIS, Theorem 1, quoted: (log Q)⁶). Remark 1.3's window
  sentence is rewritten to name both, and to say that Sono's lower exponent
  is the same 2 as here.
- **Item 10** — accepted: "optimality of the Montgomery–Taylor majorant
  (its Cor. 14)".
- **Item 12** — the repository rename gets a parenthetical
  (`anthropics/formal-math`, project `zeta23`, commit 3635e74 at tag
  v1.0). The AF26 v2 note has larger consequences: `af26-v2-assessment.md`.
- Items 2, 3, 7, 9, 11 — VERIFIED as reported; no change.
