# Reading of Drappeau–Pratt–Radziwiłł, "One-level density estimates for Dirichlet L-functions with extended support"

Status: written 17 November 2026, from 23:08 CET (clock read with `date`
before writing), by one reader working alone. Not read by a second
reader; nothing here has been through a hostile verification.

Purpose: follow-up to `DFS-2025-reading.md` §5, which named this paper
as the closest family to ours and left it unopened. Questions: what
does it prove, by what mechanism, and does it bear on our Part II, on
D'Souza's preprint, or on Part I; should we cite it, and where.

## 1. Bibliographic data

- S. Drappeau, K. Pratt, M. Radziwiłł, "One-level density estimates for
  Dirichlet L-functions with extended support" (title checked on the
  PDF, the arXiv record and Crossref; identical).
- arXiv:2002.11968 [math.NT]. Two versions (arXiv abstract page and
  API, read 17 November 2026): v1 27 February 2020 (20 KB), v2
  4 January 2023 (24 KB). The v2 PDF's date line: "January 5, 2023".
  26 pages.
- Journal: Algebra & Number Theory 17 (2023), no. 4, pp. 805–830,
  DOI 10.2140/ant.2023.17.805; Crossref issued date 2 May 2023. The
  arXiv record carries the same journal reference.
- Text read: the arXiv v2 PDF (sha256
  `e9874d0ca3288a0f25b300226b01e9bce9a3f6404ef25b68c73e47b0191b49cf`),
  converted with `pdftotext -layout`; §1, §2 and §4.4–4.5 read
  closely, §3 and §4.1–4.3 read for structure, references read in
  full. Kept in the scratchpad only; nothing copied into this project.
  The journal text was not read; numbering below is that of arXiv v2.
- v1 was not opened, so what changed between versions is not known
  here.

## 2. What the paper proves

**Family and weights (Theorem 1, p. 3).** All primitive Dirichlet
characters χ mod q, summed over q with the smooth weight Φ(q/Q),
Φ smooth and compactly supported in [1/2, 3]; no 1/φ(q) weight, no
normalisation by the family size. The abstract describes this as
"conductor ∈ [Q/2, Q]". The left-hand side is
Σ_q Φ(q/Q) Σ*_{χ mod q} Σ_{γ_χ} φ(γ_χ log Q / 2π), and the theorem
says it equals φ̂(0) Σ_q Φ(q/Q) Σ*_χ 1 + o(Q²). The scaling uses log Q,
not the conductor log q; the Remark after Theorem 1 calls this "a
suitable approximation to the conductor".

**Statistic.** The one-level density of low-lying zeros in the
Katz–Sarnak sense: ordinates near the central point at the scale
2π/log Q, weighted by an even (smooth) φ with φ̂ compactly supported.
The ordinates γ_χ are allowed to be complex ("since we do not assume
the Generalized Riemann Hypothesis we allow the γχ to be complex").
There is no n-level, pair-correlation or higher-height statement.
Note the terminology collision with our papers: our "low-lying"
(Part I title) means heights up to a power of log Q; theirs means
within O(1/log Q) of s = 1/2.

**Support.** supp φ̂ ⊂ (−2 − 50/1093, 2 + 50/1093); 50/1093 = 0.04575…,
so the support is about (−2.0457, 2.0457). The remark after Theorem 1
says the error can be made O(Q^{2−δ}) slightly inside that range after
moving terms of order Q²/log Q into the main term.

**Previous support (their p. 2–3).** (−2, 2) unconditionally, "from
minor modifications of [HR03, CLLR14]" (Hughes–Rudnick 2003;
Chandee–Lee–Liu–Radziwiłł 2014, the CLLR we cite), described as the
GL(1) analogue of the ILS range under GRH. (−2 − δ, 2 + δ) for any
δ ∈ (0, 2) under the "de-averaging hypothesis" (3) of Fiorilli–Miller
[FM15, Theorem 2.8]: that the mean square over q ~ Q of
ψ(x; q, 1) − x/φ(q) is at most Q^{−δ/2} times its average over all
classes a mod q. DPR state (p. 3) that they "make no progress" on (3).

**Hypotheses.** Theorem 1 is unconditional. Corollary 2 (proportion of
χ with L(1/2, χ) ≠ 0 at least 1/2 + 25/2236 − ε > 0.51118) assumes GRH
for Dirichlet L-functions; GRH is needed only to make the γ_χ real so
that the positivity inequality 1 − Σ φ(γ log Q/2π) ≤ 1(L(1/2,χ) ≠ 0)
applies. The paper compares this with Pratt's unconditional 0.50073
[Pra19]. (Added 23 Nov 2026: the published proof of that figure has a
reported error and no correction has appeared on the arXiv record; see
the status note in
repositioning/literature-notes-2026-11/low_lying_density_nonvanishing.md.)

## 3. Mechanism

What gives support beyond 2 is an equidistribution estimate for primes
in the single residue class 1 to moduli near Q, on average over the
modulus, proved by the dispersion method with Kloosterman-sum bounds.
No zero-density estimate, zero-free region or GRH is used for the prime
side; I found none in the text ("density" occurs only in "one-level
density").

Step by step, against the sections:

- **§2.2 Explicit formula** (from Sica's thesis, Theorem 2.2), valid
  without GRH; reduces Theorem 1 to S_φ(Q) = o(Q), a weighted sum over q
  and primitive χ of Σ_n Λ(n) n^{−1/2} (χ(n) + χ̄(n)) φ̂(log n/log Q)
  (eq. (8)); Proposition 5 gives O(Q/log Q).
- **§2.3 Orthogonality for primitive characters** (via Bui–Milinovich)
  turns the character sum into Σ_{vw} μ(v) φ(w) Σ_{n ≡ 1 (mod w)},
  eq. (9). After a dyadic partition in n ~ X, the target is
  T(Q, X) ≪ √X Q/log Q for Q²/(log Q)^6 ≪ X ≪ Q^{2+κ}. The trivial size
  is about X, so at X = Q² no saving is needed and at X = Q^{2+κ} a
  saving Q^{−κ/2} is needed (their Remark 8: the target is √X Q, not
  X, which is unlike the classical Bombieri–Friedlander–Iwaniec
  setting).
- **§2.4 How GRH is avoided.** The condition n ≡ 1 (mod w) is replaced
  by u_R(n, w) = 1_{n≡1 (w)} − φ(w)^{−1} Σ_{χ mod w, cond χ ≤ R} χ(n).
  The difference, summed back with μ(v), is a sum over primitive
  characters mod q of conductor ≤ R < q, and that sum is empty: it is
  exactly 0 (display before (10)). The small-conductor characters,
  whose zeros would otherwise need GRH or a zero-free region, are
  removed at no cost because every character of the family is
  primitive of conductor ≍ Q. The paper attributes the device to
  Drappeau's 2015 paper ("working throughout ... with characters of
  large conductors").
- **Lemma 3** (Heath-Brown identity, Pólya–Vinogradov, multiplicative
  large sieve) covers X up to about Q²; this is the "diagonal" range.
- **§2.5** reduces to w in a dyadic range W ≍ Q (up to factors Q^ε)
  and applies **Proposition 4**: for Q²/(log Q)^A ≪ X ≪ Q^{2+κ},
  κ < 50/1093, and X^{11/20}Q^{−1} ≤ R ≤ Q^{2/3}X^{−2/9},
  Σ_w Ψ(w/W) Σ_n Λ(n) f(n/X) u_R(n, bw) ≪ Q^{1−ε} √X.
- **§4 Proof of Proposition 4.** Heath-Brown identity plus a
  combinatorial lemma (Lemma 9, Corollary 10) split Λ into Type d1,
  Type d2 and Type II sums. Type d1 (Lemma 11): Poisson summation,
  reciprocity, a Weil-type bound when summing over the smooth modulus
  variable w. Type d2 (Lemma 12): "nearly identical to [BFI86,
  Section 14]". Type II (§4.4, Lemma 13): Linnik's dispersion method
  "following closely [Fou85]; see also [BFI86, Section 10]", with the
  main terms and the D₂, D₃ evaluations quoted from Drappeau 2017; the
  D₁ error term is bounded by sums of Kloosterman sums through
  **Proposition 6** (§3), a Deshouillers–Iwaniec bound with the
  dependence on the spectral parameter θ made explicit, θ ≤ 7/64 by
  Kim–Sarnak, and with the Bombieri–Friedlander–Iwaniec correction
  (arXiv:1903.01371) implemented. The numerical limit 50/1093 comes
  out of the compatibility of the Type d1/d2/II ranges in §4.5.
- The averaging over q is essential (p. 3: the extra averaging and "the
  cancellation of arguments which comes along, play an important role").

Answer to the brief's question: dispersion à la Fouvry/BFI with
Deshouillers–Iwaniec Kloosterman bounds, for a fixed residue class to
moduli ≍ Q at lengths just beyond Q²; the large sieve alone stops at
the diagonal range. Not a large sieve beyond its natural range, and no
zero-density input.

## 4. Relations

**(a) To our Part II family and statistic.**

Family: closely related. Their family (all primitive χ mod q, smooth
weight Φ(q/Q) on q ≍ Q, unnormalised) is of the same kind as our CLLR
family with weights W(q/Q); the precise normalisations differ and I
have not matched them. Statistic: different. They treat the linear
statistic at the central point; we need the second moment of a prime
polynomial at height T = (log Q)^{2+ε0}, whose off-diagonal is over
pairs of primes with p ≡ p′ (mod q).

Could their one-level input feed a pair-correlation statement? Not on
my reading, for three reasons (the second and third are my inference,
not claims of the paper):

1. Range. Our bandwidth is λ ∈ (1, 2), so all prime sums have length
   X = Q^λ < Q². The linear (trace) terms of our statistic are in
   DPR's diagonal range, which the paper itself attributes to the large
   sieve and to CLLR14; our part2-note records (P-tr) as already
   proved. DPR's new content lives at lengths Q^{2}…Q^{2.0457}, outside
   our window. It would matter only for an extension of Part II to
   λ ≥ 2, and even there only for the trace row.
2. Shape of the congruence. Proposition 4 is a first-moment statement
   for the fixed class n ≡ 1 (mod w). The pair-correlation
   off-diagonal is the congruence p ≡ p′ (mod q) between two prime
   variables, i.e. primes in the varying class p′ mod q averaged over
   classes, which is of mean-square (variance) type. DPR explicitly do
   not touch the variance-type de-averaging hypothesis (3). This is
   consistent with, and gives a published instance of, our
   `part2-note.tex` lines 765–770: "BFI/Zhang technology requires a
   fixed residue class, whereas our object is of variance type".
3. Where the small conductors sit. DPR's device (§2.4) removes small-
   conductor characters of the family modulus, which do not occur in a
   family of primitive characters. In our Part II the dangerous small
   conductors k ≤ Q^{λ−1+δ} are characters of the dual moduli
   produced by the asymptotic-large-sieve decomposition (CIS/CLLR;
   `part2-note.tex` (5b)–(5d), lines 558–610), not of the family
   modulus. On this reading the device does not transfer verbatim:
   those blocks are present, and that is where ZFS is consumed. I have
   not checked whether a reorganisation of our assembly could move the
   small conductors back to the family side; I see no reason to
   expect it.

Height: DPR work only at the central point. The prime-side estimates
are uniform over smooth weights with bounded derivatives (Corollary 10
takes a supremum over Mellin twists n^{−it} absorbed into the weight),
so a twist n^{−iτ} with τ a power of log Q plausibly costs only
powers of log Q; this is not stated in the paper and was not checked.

**(b) To D'Souza's preprint.** D'Souza does not cite DPR. A grep of his
source (read-only clone, tag `v1.0`, commit `c8fee8e2…`; `papers/`,
`README.md`, `supplementary/`) for Drappeau, Pratt, Radziwiłł,
"extended support", dispersion, Friedlander, Fouvry finds only
CLLR14 (`papers/family/s1_intro.tex` lines 79 and 137) and the DFS
entry (`papers/family/bib.bib` line 74). DPR's mechanism is also
unrelated to his: he replaces a zero-free strip by density theorems
for characters of small conductor in his ring terms; DPR never meet
small-conductor characters and use no zero information. The two
share only the family (and the use of averaging over q). DPR is not a
precedent for D'Souza's density step; DFS 2025 is (see
`DFS-2025-reading.md` §4).

**(c) To Part I.** Nothing bears on it. Part I is a single prime
modulus with the average over characters only, prime side at
X < q/2; DPR need the average over moduli and lengths ≥ Q², and their
statistic is the central one-level density. At most DPR could appear
in a general prior-work sentence on one-level densities in Dirichlet
families, which Part I does not have and does not need.

## 5. Citation proposals (proposals only; no file edited)

Line numbers are those of the current working tree
(`latex/family-theorem.tex`, `latex/part2-note.tex`). Neither file
currently cites DPR, Kowalski–Michel, Baier–Zhao or DFS (grep of
`latex/`).

**DPR, `part2-note.tex` lines 765–770** (aggregate-level Kloosterman
dispersion; "BFI/Zhang technology requires a fixed residue class").
This is the place where DPR genuinely belongs: it is the published
instance of exactly that technology in the same conductor-averaged
family. Proposed sentence, to follow "whereas our object is of variance
type.":

> In the one-level density of the same conductor-averaged family the
> residue class is fixed ($n \equiv 1 \pmod q$), and there
> Drappeau, Pratt and Radziwi\l\l{} \cite{DPR23} use this technology
> (Linnik's dispersion method after Fouvry and
> Bombieri--Friedlander--Iwaniec, with Deshouillers--Iwaniec bounds
> for sums of Kloosterman sums) to pass the diagonal support $2$
> unconditionally; they note that they make no progress on the
> variance-type de-averaging hypothesis of Fiorilli and Miller.

**DPR, `family-theorem.tex` lines 2098–2104** (sufficiency reduces to
an L² estimate; "an unconditional proof of that estimate would need
zero-free-strip input"). Optional; it guards against reading the
zero-free-strip remark as a statement about the family in general.
Proposed sentence after "Section~\ref{sec:stripthm}." on line 2104:

> For the one-level density of the same family no zero information is
> needed even beyond the diagonal support $2$ \cite{DPR23}: that
> statistic is linear in $\chi$, characters of small conductor drop
> out exactly, and the prime side is a fixed residue class; the
> second-moment statistic needed here has the variance-type congruence
> $p \equiv p' \pmod q$ instead.

**Kowalski–Michel 1999, Baier–Zhao 2008, DFS 2025 at
`family-theorem.tex` 2098–2104.** Yes for DFS, and for Kowalski–Michel
as the origin, but only after the D'Souza revision of this paragraph
(`README.md` §8 item 2) is decided, because the sentence they support
is the one saying density estimates can replace a zero-free strip.
Baier–Zhao is optional (a second example, elliptic curves). Caveat: KM
and BZ have not been opened in this project; their role is known only
from DFS Remark 1.2. Per the standing rule they must be read before
being cited. Bibliographic data from Crossref: Kowalski–Michel, "The
analytic rank of J₀(q) and zeros of automorphic L-functions", Duke
Math. J. 100 (1999), no. 3, 503–542, DOI 10.1215/s0012-7094-99-10017-2;
Baier–Zhao, "On the low-lying zeros of Hasse–Weil L-functions for
elliptic curves", Adv. Math. 219 (2008), no. 3, 952–985, DOI
10.1016/j.aim.2008.06.006. Proposed sentence:

> The claim concerns this route only. Zero-density estimates in place
> of a Riemann hypothesis are a standard device for low-lying zeros
> (Kowalski--Michel \cite{KM99}, Baier--Zhao \cite{BZ08}); Devin,
> Fiorilli and S\"odergren \cite{DFS25} apply them to the auxiliary
> Dirichlet $L$-functions produced by a trace formula, and D'Souza's
> preprint applies them to the small-conductor terms of the
> conductor-averaged family itself.

(The last clause depends on how the D'Souza paragraph is finally
worded; drop it if D'Souza is treated elsewhere.)

**At `part2-note.tex` lines 734–736** (table row R2, "zero-density with
absolute values"; wall "power-versus-log at σ near 1"). The table cell
is too narrow for a citation; put a sentence after the table (after
line 744). DFS yes: they run exactly an R2 route and it succeeds there
because the exponent at σ = 1 is negative. KM optional as origin; BZ
not needed. DPR not here (no density input). Proposed sentence:

> Route R2 is the device of Kowalski and Michel \cite{KM99}; in a
> neighbouring setting Devin, Fiorilli and S\"odergren \cite{DFS25}
> run it on auxiliary Dirichlet $L$-functions, and it closes there
> because the exponent at $\sigma = 1$ is negative, which is exactly
> what fails here ($g(1) = \lambda > 1$) when a power saving is
> demanded.

The last clause must stay consistent with whatever revision of R2
follows `README.md` §8 item 2 (D'Souza's o(1) assembly gets past this
wall by demanding less than a power saving).

Proposed bibitem for DPR:

> \bibitem{DPR23} S.~Drappeau, K.~Pratt, M.~Radziwi\l\l,
> \emph{One-level density estimates for Dirichlet $L$-functions with
> extended support}, Algebra Number Theory 17 (2023), 805--830;
> arXiv:2002.11968.

## 6. Further references in DPR relevant to pair correlation in Dirichlet families averaged over moduli

Not opened. None of DPR's references is a pair-correlation result for
Dirichlet families averaged over moduli other than CLLR14, which we
already cite. The nearest:

- [CLLR14] Chandee–Lee–Liu–Radziwiłł, Q. J. Math. 65 (2014), 63–87:
  already our CLLR; DPR credit it (with HR03) for the unconditional
  one-level range (−2, 2) in this family.
- [HR03] Hughes–Rudnick, "Linear statistics of low-lying zeros of
  L-functions", Q. J. Math. 54 (2003), 309–333: the other source of
  the (−2, 2) range; title suggests linear (one-level) statistics only.
- [FM15] Fiorilli–Miller, "Surpassing the ratios conjecture in the
  1-level density of Dirichlet L-functions", ANT 9 (2015), 13–52:
  source of the variance-type de-averaging hypothesis (3), the
  closest in shape to our off-diagonal.
- [CI02] Conrey–Iwaniec, "Spacing of zeros of Hecke L-functions and the
  class number problem", Acta Arith. 103 (2002): zero spacing, not
  averaged over moduli as far as the title says.
- [Mon73], [RS94], [RS96]: Montgomery's pair correlation and
  Rudnick–Sarnak n-level correlations; background only.
- [Dra17] Drappeau, Proc. LMS 114 (2017) and [BFI86]: the dispersion
  machinery; relevant only if a fixed-class reduction of our
  off-diagonal were ever found.

## Not done

- arXiv v1 and the journal text were not read.
- §3 (Proposition 6) and §4.2–4.4 were read for structure; the
  exponent bookkeeping leading to 50/1093 was not recomputed.
- Points (a)2 and (a)3 above are my inference about our assembly, not
  checked against `strip-theorem.md` or `part2-inertia-port.md`.
- Kowalski–Michel, Baier–Zhao and the references of §6 were not
  opened; only Crossref metadata was retrieved for KM and BZ.
