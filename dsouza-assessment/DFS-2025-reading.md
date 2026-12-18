# Reading of Devin–Fiorilli–Södergren, "Extending the unconditional support in an Iwaniec–Luo–Sarnak family"

Status: written 17 November 2026, from 23:03 CET (clock read with `date`
before writing), by one reader working alone. Not read by a second
reader; nothing here has been through a hostile verification.

Purpose: item 5 of Section 8 of `README.md` in this directory. Question:
is this paper a precedent for replacing a zero-free region or GRH by
zero-density estimates to extend the support of a low-lying-zero or
pair-correlation statement, and does it bear on our Part II text or on
D'Souza's density route?

## 1. Bibliographic data

- L. Devin, D. Fiorilli, A. Södergren, "Extending the unconditional
  support in an Iwaniec–Luo–Sarnak family".
- arXiv:2210.15782 [math.NT]. One version only: v1, submitted
  27 October 2022 (arXiv abstract page and API, read 17 November 2026;
  the PDF's own date line says "October 31, 2022"). 12 pages.
- Journal: Algebra & Number Theory 19 (2025), no. 8, pp. 1621–1635,
  DOI 10.2140/ant.2025.19.1621; Crossref gives 12 June 2025 as the
  online date. The arXiv record carries the same journal reference.
- Text read: the arXiv v1 PDF (sha256
  `20d4213c25194e6869ceaa810633e808b80eea2282fe4df6383e13d9599a99af`),
  converted with `pdftotext -layout` and read in full (all four
  sections and the references). Kept in the scratchpad only; nothing is
  copied into this project. The journal text was not read. Crossref
  lists 19 references for the journal version, including one not in
  arXiv v1 (Ricotta–Royer, Forum Math. 23 (2011)), so the published
  text differs at least in its bibliography. Theorem and lemma numbers
  below are those of arXiv v1.
- D'Souza's citation was checked in his source (repository
  `Oliverds321/simple-zeros`, tag `v1.0`, commit `c8fee8e2…`, the same
  commit as `README.md`; cloned into the scratchpad and only read):
  `papers/family/s8_remarks.tex` line 14 and `papers/family/bib.bib`
  lines 73–80. His bib entry lacks the page range and flags it as
  unverified; it is 1621–1635.

## 2. What the paper proves

**Family.** Holomorphic newforms: a Hecke eigenbasis B*_k(N) of the
newforms of fixed even weight k ≥ 2 and prime level N → ∞, with the
harmonic (Petersson) weights ω_f(N); the total weight Ω_k(N) = 1 +
O_k(1/N) (Lemma 2.4). This is the Iwaniec–Luo–Sarnak (ILS) family. It
is not a family of Dirichlet L-functions. Dirichlet L-functions enter
only as auxiliary objects in the proof (Section 3).

**Statistic.** The harmonically weighted one-level density
D*_{k,N}(φ; X) = Ω_k(N)^{-1} Σ_f ω_f(N) Σ_{γ_f} φ(γ_f log X / 2π),
X = k²N the analytic conductor, φ even Schwartz with compactly
supported Fourier transform. The zeros are ρ_f = 1/2 + iγ_f and γ_f is
allowed to be non-real, so no Riemann hypothesis for L(s, f) is used.
Only the one-level density is treated; there is no n-level or
pair-correlation statement.

**Theorem 1.1.** If supp φ̂ ⊂ (−Θ_k, Θ_k) with Θ_2 = 1 + √3/2 =
1.8660… and Θ_k = 2(1 − 1/(10k − 5)) for k ≥ 4, then, as N runs
through the primes, D*_{k,N}(φ; X) = ∫ W(O)(x) φ(x) dx + o(1), W(O)(x) =
1 + δ_0(x)/2. Θ_4 = 1.9428…, Θ_k increases to 2 and 2 − Θ_k ≍ 1/k.

**Hypotheses.** None. The theorem is unconditional. The comparison
points, from the introduction (p. 1): ILS proved the same conclusion
unconditionally for supp φ̂ ⊂ (−3/2, 3/2), and for (−2, 2) "under the
relevant Riemann Hypothesis". Remark 4.2 shows that the Grand Density
Conjecture of Iwaniec–Kowalski (p. 250) for the twisted family of
Dirichlet L-functions would give the full range (−2, 2) for every k.

I recomputed Θ_k from the infimum in the proof (end of Section 4)
numerically: the infimum over β ∈ [1/2, 1) is 1.86602540 at β ≈ √3 − 1
for k = 2 and is attained at β = 3/4 with the closed form above for
k = 4, 6, 12. This agrees with the paper.

## 3. The mechanism, and Theorem 4.1

The proof, section by section:

- §2. Explicit formula (Lemma 2.1, from ILS (4.11)); Petersson formula
  for prime level (Lemmas 2.3, 2.4); Hecke relations remove ν ≥ 3
  (Lemma 2.5). Corollary 2.6: for σ = sup supp φ̂ < 2 the one-level
  density is φ̂(0) + φ(0)/2 minus a sum over prime powers p^ν of
  Kloosterman sums S(p^ν, 1; c), c ≡ 0 mod N, weighted by
  J_{k−1}(4π√(p^ν)/c), plus O(1/log X).
- §3. The Kloosterman sums are expanded in Dirichlet characters modulo
  c by orthogonality, Σ_a χ(a) S(a, 1; c) = τ(χ)² (Lemma 3.1; c is
  truncated at C = N^{1+1/(2k−3)} using the Bessel decay). Each
  character sum over primes is written by Mellin inversion as a contour
  integral of L′/L(s + 1/2, χ) for the primitive χ mod d | c, d > 1
  (Lemma 3.2, Lemma 3.3 for the transform Ψ), and the contour is moved
  to Re s = −1 (Proposition 3.4). What remains is a sum over the
  nontrivial zeros of these auxiliary Dirichlet L-functions, taken in
  absolute value: Proposition 3.4 bounds the error by
  N^{σ(k/2−1)+ε} times the supremum over N ≤ D < C, 1/2 ≤ β < 1,
  1 ≤ T ≤ N^5 of N^{σβ} D^{−k} T^{−2} times the number of zeros with
  Re ρ ∈ [β, β + 1/log N), |Im ρ| ∈ [T − 1, 2T), of primitive χ mod d,
  d ∼ D, d ≡ 0 mod N.
- §4. Since D < N², d = fN with (f, N) = 1, and χ = ψξ with ψ
  primitive mod f and ξ primitive mod N. The count is therefore a
  zero count for Dirichlet L-functions averaged over moduli f ∼ D/N
  (up to N^{1/(2k−3)}) and twisted by the characters of the fixed
  modulus N. For 1/2 ≤ β < 1/2 + ε the Riemann–von Mangoldt count
  suffices; for β ≥ 1/2 + ε Theorem 4.1 is applied.

**Theorem 4.1** (as printed). Fix ε > 0. For 1/2 + ε ≤ β ≤ 1, h ∈ ℕ,
Q ≥ 1,

  Σ_{q ≤ Q, (q,h)=1} Σ*_{ψ mod q} Σ_{ξ mod h} N(β, T, ψξ)
    ≪_ε (hQT)^{(2+ε)(1−β)} + (hQ²T)^{(1−β) min(3/(2−β), 3/(3β−1))} (log hQT)^{O_ε(1)},

with N(β, T, χ) the number of zeros with real part ≥ β and |Im| < T.
Its proof is two sentences: "a slightly modified version of
[IK, Theorem 10.4]", with the remark that the implied constants depend
on ε only, not on β. It is a hybrid zero-density estimate averaged over
moduli, with the Montgomery exponent 3/(2−β) for β ≤ 3/4 and the
Huxley-type exponent 3/(3β−1) for β ≥ 3/4; the maximum of the minimum
is 12/5, at β = 3/4 (checked numerically). It is not log-free: the
second term carries a power of log.

**How the support comes out.** With D = N and T = 1 the worst case,
the error is a sum of N^{σ(β+k/2−1)−k+2(1−β)} (from the first term,
admissible for all σ < 2) and N^{σ(β+k/2−1)−k+(1−β)c(β)} with c(β) the
minimum above; requiring a negative exponent for every β gives σ < Θ_k.
Under GRH every zero has β = 1/2 and the same bookkeeping gives σ < 2.
So the density estimate is the key and only new input, and it is a
density estimate for the auxiliary Dirichlet L-functions produced by
the Petersson/Kloosterman off-diagonal, not for the family's own
L(s, f). The paper says so in Remark 1.2: density estimates replacing
RH in low-lying-zero problems go back to a hint of Brumer and were used
by Kowalski–Michel (holomorphic forms) and Baier–Zhao (elliptic
curves); "the novelty in our approach is to use such estimates after
an application of the Petersson formula", that is, for Dirichlet
L-functions.

Two features that matter for the comparison below:

1. The extension is beyond the unconditional limit (3/2 of ILS) up to,
   not beyond, the GRH limit 2. Θ_k < 2 for every k; the density
   hypothesis would close the gap (Remark 4.2).
2. Every error is a power saving N^{−δ}, and zeros near β = 1 cost
   nothing special: at β → 1 the exponent is σk/2 − k, negative for
   σ < 2, because the Bessel factor gives the weight d^{−k}. The
   binding β is interior (√3 − 1 or 3/4), where the density exponent
   is largest. No log-free estimate and no o(1)-level bookkeeping are
   needed.

**How D'Souza uses Theorem 4.1.** He does not use it in either
theorem. His only citation (`s8_remarks.tex` line 14, subsection
"What would improve the constants") says that his threshold 5/3 is set
by the bulk estimate (M) on [3/4, 4/5], where 3/(2−σ) runs from 12/5 to
5/2, and that a bulk exponent 12/5 "as stated in [DFS25, Theorem 4.1],
whose primary sources we have not opened" would give the threshold
12/7 and the constant 0.9117; these values are "not claimed". The
arithmetic of the threshold is right: his bulk condition
A*(2 − 2/α) < 2 gives α < 5/3 at A* = 5/2 and α < 12/7 at A* = 12/5.
On [1/2, 4/5] the minimum in Theorem 4.1 is at most 12/5 everywhere, so
Theorem 4.1 does supply a bulk exponent 12/5 for unweighted sums over
q ≤ Q, ψ primitive mod q (take h = 1). My own inference, not checked
against D'Souza's Lemma 6d: the extra term (QT)^{(2+ε)(1−β)} is
dominated by (Q²T)^{c(β)(1−β)} on [3/4, 4/5], where c(β) ≥ 15/7 > 2,
and his hyperbolic family (conductor and height trading against each
other) would be covered dyadically by Theorem 4.1's uniformity in Q
and T. The (log)^{O(1)} factor is harmless in the bulk, where the
saving is a power; near σ = 1 he still needs the log-free (J), which
Theorem 4.1 does not replace. D'Souza's statement that the 12/5 bulk
rests on sources he has not opened stands: DFS give no proof beyond the
pointer to IK Theorem 10.4, which I did not open either.

## 4. Relation to D'Souza and to our Part II

**To D'Souza: a precedent for the idea, in a different family, and not
for the hard step.** The common structure is real: in both, the
family's off-diagonal (Kloosterman sums for DFS; the Farey rings and
Gauss sums of D'Souza's step (5), `README.md` §3) is expanded into
Dirichlet characters of smaller conductor, an explicit formula turns
the prime sums into sums over the zeros of those auxiliary
L-functions, and a hybrid zero-density estimate averaged over the
moduli replaces the Riemann hypothesis for them. In both the threshold
is set by the bulk maximum of the density exponent (DFS: β = 3/4 or
√3 − 1; D'Souza: 5/2 at σ = 4/5 from (M)), and in both the density
hypothesis would reach the conditional limit (DFS Remark 4.2: support
2; D'Souza §8: α₀ = 2). The differences: (i) family and statistic
(holomorphic newforms of prime level, one-level density, against all
primitive Dirichlet characters averaged over moduli, a pair-correlation
form-factor bound feeding the rank–trace certificate); (ii) DFS replace
GRH for the auxiliary L-functions, D'Souza replaces what in our Part II
is a zero-free strip; (iii) DFS have power savings throughout and no
difficulty at σ near 1, whereas D'Souza's proof has to accept an o(1)
saving, (log Q)^{−θ}, and uses the log-free (J) exactly at σ near 1.
Point (iii) is the step that our own analysis declared closed, and DFS
contain nothing that bears on it. Nor are DFS the first: by their own
Remark 1.2 the replacement of RH by density estimates in low-lying-zero
statistics goes back to Kowalski–Michel (1999) and Baier–Zhao (2008),
after a hint of Brumer (1992).

**To our Part II text (line numbers of the current working tree).**

- `latex/family-theorem.tex` lines 2098–2104 ("along the route analysed
  there, sufficiency reduces to a power-saving L² estimate …, and an
  unconditional proof of that estimate would need zero-free-strip
  input"): DFS do not contradict it. The claim is scoped to one
  estimate on one route, and DFS concern another family. What DFS show
  is that "density estimates for auxiliary Dirichlet L-functions in
  place of RH" was a standard device in the low-lying-zero literature
  before this project, and the Part II text never mentions it: none of
  Kowalski–Michel, Baier–Zhao, Drappeau–Pratt–Radziwiłł or DFS is cited
  in `latex/` (grep). A reader of lines 2098–2107 could take the
  zero-free-strip claim as a statement about unconditional routes in
  general; with D'Souza's preprint in view that reading is wrong, and
  DFS is the published precedent for the technique.
- `latex/family-theorem.tex` lines 2193–2196 (Theorem S weaker than
  GRH in three directions): not affected.
- `latex/part2-note.tex` lines 734–736 (route R2, "zero-density with
  absolute values", wall "power-versus-log at σ near 1 (g(1) = λ > 1)"):
  DFS run exactly an R2 route (absolute values over zeros in
  Proposition 3.4, density in §4) and it works there because their
  exponent at σ = 1 is negative for every support below 2. That is
  consistent with our diagnosis of the wall (the wall is a property of
  the exponent at σ = 1, which in our family is λ > 1 under a
  power-saving demand); DFS do not remove it. What removes it in the
  neighbouring family is D'Souza's o(1) assembly with (J), as
  `README.md` §8 item 2 says.
- `latex/part2-note.tex` lines 799–815 (the verdict "any route that
  bounds the small-conductor blocks in absolute value is quasi-RH-hard
  at every λ > 1", and "all unconditional μ/Λ-savings are of
  exp(−c√log) class and cannot close a fixed power gap"): DFS do not
  bear on the verdict, which concerns our family. They are a reminder
  that density estimates do give fixed power savings for zeros bounded
  away from σ = 1, which line 812–813 does not acknowledge as a class
  of savings; whether that matters in our family is the R2 question
  above.
- `latex/part2-note.tex` lines 60–64 (abstract, "quasi-RH-hard"): no
  separate bearing beyond the two items above.

Recommendation, if Part II is revised: cite DFS (with Kowalski–Michel
as the origin, per DFS Remark 1.2) where the text says what an
unconditional route would need, as the known device that D'Souza's
density route instantiates in the conductor-averaged Dirichlet family.

## 5. Further precedents among its references

From the arXiv v1 reference list and Remark 1.2; not opened unless
stated.

- Kowalski–Michel, Duke Math. J. 100 (1999), 503–542: density
  estimates for automorphic L-functions in place of RH in low-lying
  zeros of holomorphic forms (DFS Remark 1.2). The origin of the idea
  in this literature.
- Baier–Zhao, Adv. Math. 219 (2008), 952–985: the same for families of
  elliptic-curve L-functions (DFS Remark 1.2).
- Brumer, Invent. Math. 109 (1992), 445–472: where DFS say the idea was
  first hinted.
- Drappeau–Pratt–Radziwiłł, "One-level density estimates for Dirichlet
  L-functions with extended support", Algebra Number Theory 17 (2023),
  805–830 (DOI from Crossref): named by DFS as an unconditional
  large-support result "in the family of Dirichlet L-functions". This
  is the family closest to ours (one-level density, moduli averaged)
  and should be opened next; I have not checked its hypotheses or its
  method.
- Fouvry–Kowalski–Michel, Duke Math. J. 163 (2014): unconditional large
  support for symmetric-square L-functions of prime level (DFS Remark
  1.2); trace-function methods, not density, as far as DFS say.
- Devin–Fiorilli–Södergren, "Low-lying zeros in families of holomorphic
  cusp forms: the weight aspect", Q. J. Math. (arXiv:1911.08310):
  supplies Lemmas 2.2 and 4.1 used in Corollary 2.6.
- The "forthcoming paper" of Remark 1.2 on Maass forms in the level
  aspect: arXiv:2505.18712, "Low-lying zeros in families of Maass form
  L-functions: an extended density theorem" (found by the arXiv author
  search for Devin and Fiorilli; not opened).
- Ricotta–Royer, Forum Math. 23 (2011), 969–1028 (symmetric-power
  L-functions, level aspect): in the journal version's reference list
  only; context unknown.
- Classical density sources cited: Linnik (1946), Montgomery LNM 227
  (1971), Iwaniec–Kowalski Theorem 10.4 (the source of Theorem 4.1).

## Not done

- The journal version (ANT 2025) was not read; only its Crossref
  metadata. Statements may differ from arXiv v1 in numbering or detail.
- Iwaniec–Kowalski Theorem 10.4 was not opened, so the exact form of
  Theorem 4.1 and the "slight modification" (twist by ξ mod h,
  uniformity in β) rest on DFS's word.
- Lemmas 2.3–3.3 and Proposition 3.4 were read for structure, not
  verified line by line; the final exponent optimisation was
  recomputed numerically only.
- Whether DFS Theorem 4.1 actually fits D'Souza's hyperbolic block
  sums (his Lemma 6d and Proposition Z) was argued in one paragraph
  above, not checked against his text.
- None of the further precedents in Section 5 was opened; in
  particular Drappeau–Pratt–Radziwiłł, the closest family, was not.
- No wider prior-art search on density estimates replacing GRH in
  pair-correlation statistics of Dirichlet families was made beyond
  this paper's own references.
