# Assessment of O. D'Souza, "Simple zeros on the critical line of primitive Dirichlet L-functions on average over moduli q ≤ Q: the killed kernel and the Shell kernel"

Status: written 17 November 2026, 00:17–00:22 CET (clock read with
`date` before and after), by one reader working alone; not yet read by a
second reader. Nothing below has been through a hostile verification of
its own.

**Second reading (17 November, 23:21):** a hostile Fable reader
confirmed everything this file says about the preprint
(`REVIEW-2.md`), with four corrections that take precedence over the
text below: (1) family-theorem.tex 2098-2104 is not outdated; it is
scoped to the route analysed there, and 2118-2125 already say an
upper bound suffices; (2) "for lambda < 5/3 his Theorem K gives the
pure kernel" is an inference, not a theorem of his (Section 8 should
hedge as Section 3 does); (3) the commit of 17 August claims 0.72128,
certified only in the revision of 24-25 August, and its abstract
flags the hypotheses at lambda > 1 as resting on a file-level audit,
so "earliest written proof" needs that caveat; (4) the predecessor's
own headline Lean theorems depend on one sorry (a sharp large sieve),
which the family headlines do not reach.

Source: github.com/Oliverds321/simple-zeros, tag `v1.0`, commit
`c8fee8e21ad93b3504b215d6a6098b96cb7a0cea` (the only commit of the
repository; author and committer "Claude", dated 2026-10-03 14:22:05
UTC). The paper is `papers/family/` there: thirteen TeX files and
`main.pdf` (50 pages, sha256 `827dd13b…c429d`, created 3 October
11:31 UTC). Read in full: every TeX file of the family paper except
`unicode_lean.tex` (character declarations), its `bib.bib`, the head of
`RELEASE_NOTES.md`, and the Lean files named in Section 5. The PDF was converted to text and its two theorem statements
compared with the TeX; it was not read page by page. The repository was
cloned into an empty scratch directory and only read: nothing in it was
built or run. No third-party file is copied into this project.

Also consulted: the predecessor preprint (github.com/Oliverds321/RH-72,
cloned, history read, abstract, Theorem 1 and the variational section of
`paper/paper.tex` at commit `d6df61c` read); Jutila, Math. Scand. 41
(1977), pp. 45–47 (journal PDF, sha256 `f6e9038a…`); Bombieri,
Astérisque 18, 2nd ed., pp. 76–77 (Numdam PDF, sha256 `c1969cbf…`).

The work is AI-produced by its own statement (its §1.6: produced
"substantially" by Claude under the author's direction; the proofs on
paper and in Lean written and cross-checked by agents; a review by an
OpenAI model before release). It says of itself that it is unrefereed
and that its Lean development has not been rebuilt outside its project.
It carries no DOI and no arXiv identifier; a search of Zenodo by creator
and of arXiv by author on 17 November found none. It does not cite this
project, Johns, Hua–Yang or Ye (grep over all `.tex`, `.md`, `.bib`).

**Verdict.** Two theorems for the unweighted family of all primitive
characters of modulus 1 < q ≤ Q at height T = (log Q)^{r₀+ε}, r₀ ≥ 3:
0.7235 with no hypothesis, and 0.9059137927 with two published
zero-density estimates carried as hypotheses. I found no error that
touches either statement. Both constants, and every side condition of
the two profiles that I could state in rational arithmetic, were
recomputed exactly and agree to all printed digits. The two zero-density
hypotheses match the published statements as printed in the two sources,
which I read. The newest part (the "Shell route") was checked at the
level of its exponent bookkeeping and of each lemma's reduction, and it
holds together; it was not verified line by line, and the Lean
development was read statically only, so "kernel-checked" remains the
source's claim. For this project the second theorem is the important
one: in a family next to the one of our Part II it obtains the form
factor min(|α|, 1) for 1 < |α| ≤ 5/3 − 1/500 from zero-density theorems,
where our Theorem S assumes a zero-free strip and our obstruction
analysis declared the density route closed. Theorem S is not implied
(other weights, and it reaches bandwidth 2), but below bandwidth 1.882
its conditional constant is now smaller than an unconditional one in the
neighbouring family.

## 1. The statements

Notation of the source: 𝔉_Q is the set of primitive characters of
modulus 1 < q ≤ Q, each with weight 1 (no smooth weight in q/Q, no
factor q/φ(q) or 1/φ(q)). N_χ(T, 2T) counts the zeros of L(s, χ) with
0 < β < 1 and T < γ ≤ 2T with multiplicity; N⁰ˢ_χ counts those that are
simple and have β = 1/2. Q is an integer. The height is one function of
Q, T = (log Q)^{r₀+ε}, with r₀ ≥ 3 and ε > 0 fixed; there is no
uniformity over a range of T.

| | Source | In our notation |
|---|---|---|
| Thm 1.1 ("killed kernel") | there are Q₀, c > 0 depending on r₀, ε with Σ_χ N⁰ˢ_χ(T,2T) ≥ (0.7235 − c·log log Q / log Q) Σ_χ N_χ(T,2T) for all integers Q ≥ Q₀ | liminf_Q of the family ratio N⁰ˢ/N ≥ 0.7235, family = all primitive χ of conductor ≤ Q unweighted, T = (log Q)^A for any fixed A > 3; no hypothesis |
| Thm 1.2 ("Shell kernel") | assume (J) and (M); for 0 < θ < 503/1994 there are Q₀, c depending on r₀, ε, θ with the same inequality at 0.9059137927 − c (log Q)^{−θ} | the same ratio ≥ 0.9059137927, with two zero-density theorems as displayed hypotheses |

(J): Σ_{r ≤ R} Σ*_{χ mod r} N(σ, H, χ) ≪_{ε₁} (R²H)^{(2+ε₁)(1−σ)} for
4/5 ≤ σ ≤ 1, H ≥ 1, R ≥ 1 (Jutila 1977, Theorem 1, (1.8)).
(M): the same sum ≪ (HR²)^{3(1−σ)/(2−σ)} (log HR)^A for some A, for
1/2 ≤ σ ≤ 1, H ≥ 2 (Montgomery 1969 in the form of Bombieri's
Théorème 20). Both count primitive characters with ζ included, zeros
with multiplicity in the closed rectangle σ ≤ β ≤ 1, |γ| ≤ H.

Not claimed by the source, in its own words (§1.3): any value for the
moduli Q/2 < q ≤ Q in the Shell theorem, bounded height, the even and
odd subfamilies, distinct zeros, any statement at a finite Q, anything
about one L-function. The values 0.9031776196 (dyadic) and 0.9529568963
(distinct) appear only as unclaimed remarks.

Differences from the families of this project: Part I is the characters
modulo one prime at T = (log q)^{2+ε₀} (bandwidth below 1); the prime
moduli are a subfamily of density about 1/log Q of 𝔉_Q, so neither
theorem says anything about Part I or about Corollary "prime-conductor
bridge". Part II (Theorem S) is the smoothly weighted family of
Chandee–Lee–Liu–Radziwiłł. Johns's families are conductor ranges
[ηQ, Q] with the weights w(q/Q)·q/φ(q).

## 2. Is Theorem 1.1 unconditional? Are (J) and (M) theorems?

**Theorem 1.1.** Yes, as far as the inputs go: none is a hypothesis.
The analytic inputs, with their status in the source:

| Input | Where used | Status |
|---|---|---|
| Six statements H1–H6 of Alpöge–Furman (rank–trace certificate for the direct sum of per-character Gram blocks, grid Gram identity, positivity of φ²⋆φ², Gevrey-2 ramp lemma, ends majorants, q-uniform local zero count) | certificate and zero side | theorems of the Lean artifact of arXiv:2608.13637, re-parametrised by the source to bandwidth λ < 2 (its §2.2); the source imports them, I did not compare them with AF's text |
| The predecessor preprint, §§4–10 (in-zone evaluation, trace row, ends, tail, design) | everything except the out-zone | proved in the predecessor and, by the source's account, in its Lean library `ZetaQ`; **not read here** beyond the abstract and Theorem 1 |
| Multiplicative large sieve in Gallagher's form Q² + πN | out-zone | classical (Gallagher 1967); re-proved in Lean by the source's account; form as published |
| Gallagher's inequality with a zero set (Lemma K.2), from Montgomery 1978, Lemma 1 | the new step | proved in the paper; proof read and correct |
| Gauss sums of primitive characters, Ramanujan sums (Montgomery–Vaughan §9.1, Thm 9.7) | Lemmas K.1, K.4 | textbook; as published |
| Σ_{r ≤ R} μ²(r)/φ(r) ≥ log(R+1) | hole lower bound | textbook (MV (3.18)) |
| Prime number theorem in the form Σ_{n≤y} Λ(n) − y = o(y (log y)^{−A}) for one fixed A, and a Mertens bound with constant log 4 + 4 | Lemma K.6 | classical; Lean theorems of the tree by the source's account |

The proof on paper is the predecessor's proof with one step replaced
(Section 3 below); the paper is therefore not self-contained for
Theorem 1.1.

**Theorem 1.2** adds: the smooth explicit formula in Weil's form (from
the AF artifact), Tao's inequality |Σ_{m ≤ x, (m,d)=1} μ(m)/m| ≤ 1
(Bull. Aust. Math. Soc. 2010; as published, to my knowledge), Gallagher's
L² lemma (1970), and the two density estimates.

**(J)** read at the source: Jutila, "On Linnik's constant", Math.
Scand. 41 (1977), p. 46: N(α, T, χ) is the number of zeros in
α ≤ σ ≤ 1, |t| ≤ T; N*(α, T, Q) = Σ_{q ≤ Q} Σ*_{χ mod q}; Theorem 1:
for 4/5 ≤ α ≤ 1, T ≥ 1, N*(α, T, Q) ≪_ε (Q²T)^{(2+ε)(1−α)}, the
constant depending on ε. The source's (J) and its Lean proposition
`JutilaHybrid` are this statement; the range Q ≥ 1 and "with
multiplicity" are the usual reading and are not printed in the theorem.

**(M)** read at the source: Bombieri, Astérisque 18 (2nd ed., 1987),
§10, pp. 76–77: N(α, T; χ) is the number of zeros in α ≤ σ ≤ 1,
|t| ≤ T, T ≥ 2; Théorème 20: Σ_{q ≤ Q} Σ*_χ N(α, T; χ) ≪
(TQ²)^{3(1−α)/(2−α)} (log TQ)^A; "A = 19" is at the end of the proof
(seen in the PDF's text layer near p. 80, where the source puts it; that
page was not viewed). The range 1/2 ≤ α ≤ 1 of the source's (M) is not printed in the
statement of the theorem; it is the range of the proof (p. 77). The
source uses (M) only for 1/2 + ε₁ ≤ σ ≤ 4/5, where the exponent is
Montgomery's. So both are published theorems in the form used. I read
the statements, not the proofs, and did not open Montgomery's 1969 paper
or Huxley–Jutila.

**Why hypotheses then.** The source's reason (§1.1): they are the only
inputs it has "neither re-derived nor formalised". That is a statement
about the formal proof, and it is the honest form: the Lean theorem is
`ZeroDensityInput → …`. For the mathematics, Theorem 1.2 is
unconditional if the paper's proof (or the Lean proof) is correct.

## 3. The proof architecture

**Common frame** (from the predecessor, its §3; the source's
Proposition 2.1). The AF rank–trace inequality on the family Gram
matrix: if tr Ĝ ≥ (1 − o(1))𝒩 and ‖Ĝ‖²_F ≤ (B* + o(1))𝒩 then the
proportion is at least 2 − B*. With window density v on
[−λ/2, λ/2] and ψ = v⋆v,

    B_k(v) = ψ(0) + ∫ k(α) ψ(α) dα = ∫v² + ∬ v(x) v(y) k(x−y) dx dy,

where k is an upper bound for the family second moment of the prime
polynomial at dual variable α (the form factor), in units of
(T/2π)·log(QT/2π) per character. This is the functional of our Lemma
"rank–trace" and Section "Part II outlook", and of Johns's (1.5); the
flat profile with k = min(|α|, 1) gives our H₂(λ). Only an upper bound
for the second moment is needed, because g = φ²⋆φ² ≥ 0 (H3) lets a
pointwise bound be integrated; this is what plays the role of the
positivity argument.

**Bandwidth.** λ* = 1.2507321515 for Theorem 1.1 and λ = 191/100 for
Theorem 1.2; the prime polynomial has length X = (QT/2π)^λ > Q. The only
essential condition is X = o(Q²/(log Q)^B) (its §2.5).

**Zones.** In-zone |α| ≤ 1 − 3 log log Q / log Q: kernel |α|,
evaluated in the predecessor (character orthogonality below the
modulus; not read here). A strip of width O(log log Q / log Q) below
α = 1: large sieve, kernel C|α|, C = lim Q²/|𝔉_Q| = π⁴/18 = 5.4116.
Out-zone 1 < |α| ≤ λ: this is all that changes.

- Predecessor (17–18 August): large sieve pointwise in s, kernel C|α|.
  Constant 0.7212.
- Theorem 1.1: kernel C·min(|α|, 1). The family sum is bounded by the
  sum of |S(ϑ)|² over the Farey fractions of level Q (Lemma K.1, which
  drops the factor q/φ(q) ≥ 1). Gallagher's large sieve inequality is
  applied to the points with denominator > R₀ = N/(QT·K₁) with a zero
  set: no such point lies within 1/(rQ) of a/r, r ≤ R₀, so the L² mass
  of S on those arcs is subtracted (Lemmas K.2, K.3). That mass is at
  least (log R₀)·(T/2π)(1 − O(1/log Q)): on each arc it is ≥
  μ²(r)/φ(r) times the mass at 0 by the Ramanujan-sum identity and
  Cauchy–Schwarz (K.4), and the mass at 0 is computed from the prime
  number theorem with a (log)^{−A} error, which suffices because T and
  K₁ are powers of log Q (K.6). Result: the diagonal log N is cut down
  to log(QT) for N > QT. Off-diagonal terms are never expanded; the
  off-diagonal main term is the hole mass.
- Theorem 1.2: kernel 1 on (1, α′], α′ = 2497/1500, and C on (α′, λ].
  Steps: (1) the vector is reduced to primes > Q near N = e^s (cost
  o(1), Lemma 1′); (2) on such vectors the family sum is exactly a
  signed sum over Farey fractions with weights Ω(d) =
  (φ(d)/d)·Σ_{e ≤ Q/d, (e,d)=1} μ(e)/e (Lemma 1); (3) a smoothed local
  density of this signed measure at scale ε/N equals the mean |𝔉_Q|,
  up to o(1), outside the "shells" |ϑ − a/r| < K/(rQ), r ≤ R₁ ≈
  N(log Q)⁷/Q (Lemmas 2, P; this is an equidistribution statement for
  Farey fractions with multiplicative weights); it vanishes in the
  holes |ϑ − a/r| < 1/(rQ) and is O(Q²) on the rings between; (4) so
  the family sum is at most |𝔉_Q|·(‖a‖² − Hole) + O(Q²)·Ring, and
  ‖a‖² − Hole ≈ (T/2π)·log(QT) as before; (5) the ring mass is
  expanded in characters modulo r ≤ R₁ by Gauss sums, the principal
  model is removed, and each twisted prime sum on |β| ≤ K/(rQ) is
  written by the explicit formula as a sum over zeros of L(s, χ*),
  conductor ≤ R₁, height up to about 2T + KN/(rQ) (Proposition Z);
  (6) the resulting mean square T·Σ N^{2β−2} over this "hyperbolic"
  family, where R²H ≤ N^{2−2/α+o(1)}, α = s/log Q, is o(T·s): zeros
  with β ≤ 4/5 by (M) with a power saving when (5/2)(2 − 2/α) < 2,
  that is α < 5/3; zeros with β ≥ 4/5 by the log-free (J), which gives
  only a saving (log Q)^{−θ} and is the source of the slow rate.
  Averaging over q is used in the large sieve, in the Farey
  equidistribution of step (3), and in the predecessor's trace row.

I checked the exponent arithmetic of step (6) independently: bulk margin
2 − (5/2)(2 − 2/α′) = 9/2497, saving at σ = 4/5 equal to 9/12485,
𝔠 = 4 − 4/α′ = 3988/2497, θ = (2 − 𝔠)/𝔠 = 503/1994
(`scripts/dsouza_constants.log`).

**(a) Against Johns.** The out-zone device of Theorem 1.1 is the same
phenomenon as Johns's flattening Λ → Λ − Λ_R, seen from the frequency
side: both remove the major-arc mass of the prime polynomial and obtain
the plateau of the diagonal at log Q. The functional of Theorem 1.1 is
exactly Johns's p(λ; F_C) with C = π⁴/18 (Section 4). It is the
counterpart, for the unweighted family, of Johns's Theorem 1.4(b),(c)
and Corollary 1.5 (0.7382 and 0.7224 with C = 4.175 and 5.5657 for his
weights). Dates: Johns 30 September, D'Souza 3–5 October; neither cites
the other. Theorem 1.2 has no counterpart in Johns: for flat weights
Johns stops at the large sieve constant, because the Farey density near
rationals of small denominator exceeds the mean by a constant factor.
D'Souza accepts that excess (his rings) and shows that the prime
polynomial has little mass there. Johns reaches constant 1 on all of
(1, 2) by changing the weights (log-wide, η → 0) and needs no
information on zeros; D'Souza keeps the natural weights, needs density
theorems, and stops at 5/3. Johns's 0.9322 (weighted) and D'Souza's
0.9059 (unweighted) are for different families and neither contains the
other. Johns also uses a signed Farey measure on Q-rough vectors.

**(b) Against our Theorem S.** Same certificate, same target form
factor, same conductor range for the dangerous terms: our "small
blocks" of conductor k ≤ Q^{λ−1+δ} are his rings, r ≤ R₁ =
Q^{α−1+o(1)}. The differences: (i) we decompose by the asymptotic large
sieve of Conrey–Iwaniec–Soundararajan and CLLR and bound each small
block pointwise, which needs a zero-free strip β > 1/λ at
polylogarithmic height; he bounds the blocks in mean square over the
characters and so needs only the number of zeros, at heights up to a
power of Q for small r (the product of conductor and height is bounded
by N/Q). The two hypotheses are not comparable: ZFS says nothing at
height Q^{α−1} for ζ, the density theorems say nothing pointwise. (ii)
We asked the remainder for a power saving (Lemma D of the Part II
note); his assembly needs o(1) relative to the diagonal and gets
(log Q)^{−θ}. (iii) His weights are sharp and unnormalised; ours are
W(q/Q) in the CLLR normalisation.

What it implies, contains or overtakes among our Part II statements:

- H₂(λ) = 1 − 1/(3λ²) as the value of the certificate at the flat
  profile: untouched; it is the flat-profile value of his functional
  with the kernel min(|α|, 1).
- The hypothesis P(λ) (asymptotics of trace and second moment): not
  proved by him; he proves the upper bound that the certificate needs,
  for the sharp family, for |α| ≤ α′ < 5/3.
- Theorem S: **not implied** (other weights; and it is stated for every
  λ < 2). **Overtaken in value** for λ < 1.882: there
  H₂(λ) < 0.9059137927, which he states without a zero-free strip for
  the unweighted family. For λ ≤ α′ his Theorem K gives, by the same
  argument but not as a stated theorem, the pure kernel min(|α|, 1) and
  hence p(λ) of `extremal-note/` (for example p(5/3) = 0.8950 against
  H₂(5/3) = 0.88); the design layer for other bandwidths is not in the
  source, so this is my inference. For 1.882 < λ < 2 Theorem S still
  asserts more, conditionally, up to 11/12; Johns's weighted 0.9322
  already exceeds that.
- The obstruction analysis: see Section 8.

**(c) Against Alpöge–Furman.** AF's Theorems A and B are per function,
at bandwidth ≤ 1. Their Remark 7.2 (version 2, 19 August) states
without proof 0.811 for the weights (1 − q/Q)² with a weighted large
sieve of constant 1.263… at bandwidth 3/2. D'Souza imports AF's
certificate and zero side from the Lean artifact and supplies the family
prime side himself; his weights are sharp, his large sieve constant in
the killed zone is the classical π⁴/18. He quotes Remark 7.2 and
declines to compare numbers. His predecessor is dated one to two days
before AF's version 2. One fact not in the paper: his Lean library
proves the local density lemma (his Lemma 2(a) and Lemma P) for three
families, the third being the weights (1 − q/Q)²·q/φ(q)
(`ZetaShell/Skeleton/A2P_LineProfile.lean`, `Fam.weighted`); no theorem
for that family is stated anywhere in the release.

## 4. The constants

Recomputed here in exact rational arithmetic by
`scripts/dsouza_constants.py` (own code; the data typed in from the
paper's §6 and from the Lean constants; log in
`scripts/dsouza_constants.log`):

| Quantity | Source | Recomputed |
|---|---|---|
| 2 − B^K_{C⁺}(v_d), design profile of degree 6, λ* = 2501464303/2·10⁹, C⁺ = 541161617/10⁸ | 0.7235110849… | 0.7235110849460358… (exact rational; ≥ 0.7235 + 1.1·10⁻⁵, not ≥ 0.7235 + 1.2·10⁻⁵, as its Lean file states) |
| the same profile with the predecessor's kernel C\|α\| | 0.7212536292 | 0.7212536292004… |
| 2 − B_{α′}(v_p), profile S53-L75 of degree 12, λ = 191/100, α′ = 2497/1500 | 0.90591379273786… | 0.9059137927378622…; slack over the claimed value 3.786·10⁻¹¹; the next ten-digit value fails |
| S53-L75: a = λ⁻¹∫p², b = λ⁻¹∫p⁴, p(λ/2) | 0.7500002000, 0.62398, 0.19676 | 0.750000200001, 0.62397885, 0.1967635181; p′ has no zero in (0, λ/2] (Sturm chain), so 0 < p ≤ 1 and p decreases |
| ψ_{v_p}(1) for S53-L75 | 0.2205333844 | 0.2205333844 |
| D53-L75 (not claimed), λ = 93/50 | 0.90317761969178… | 0.9031776196917822… |
| C⁺ − π⁴/18 | 1.44·10⁻⁹ | 1.4443·10⁻⁹ (mpmath) |
| (3 − B)/2 for S53-L75 (not claimed) | 0.9529568963 | 0.9529568963 |

**The kernels are not the kernel min(|α|, 1).**

- Theorem 1.1: k = |α| on [0, 1] and the constant C = π⁴/18 on (1, λ].
  This is Johns's majorant F_C. Its certified value 0.7235110849 is
  **below** the extremal value for this kernel: a step-function search
  (floating point, evidence only) gives 0.7237664 at λ*, and 0.7237927
  at the best bandwidth 1.2768, against the source's 0.723795 at 1.2768.
  As anchors the same code gives 0.722430 and 0.738262 for C = 5.5657
  and 4.175, against Johns's published 0.722418 and 0.738253 (lower
  bounds). With the kernel min(|α|, 1) the same profile would give
  0.7582, below p(λ*) = 0.7974762 of our closed form, as it must be.
  The theorem's constant lies between p(1) = 0.6725007 and
  p(12/11) = 0.7274851.
- Theorem 1.2: k = min(|α|, 1) on [0, α′] and C on (α′, λ]. The
  certified 0.9059137927 is **below** the extremal value for this
  kernel (step functions: 0.9059208 at λ = 1.91 and 0.9059220 at 1.99;
  the source says 0.9059227) and lies strictly between
  p(α′) = 0.8946873, which is what a window of bandwidth α′ could give
  at best, and p(191/100) = 0.9242383, which would need the kernel 1 up
  to 1.91. The same profile with the pure kernel min(|α|, 1) gives
  0.9148100 < p(1.91). The gain over p(α′) comes from widening the
  window into the penalised zone.
- For the kernel min(|α|, 1) itself the source quotes one number, the
  decimal 0.9322826… at bandwidth 2, attributed through its predecessor
  to Sono. The predecessor (its §11, read) computes 0.9322826239 by
  Richardson extrapolation of a linear solve
  (`scripts/gate3_so16.py`, read, not run) as a calibration against
  Sono's 0.93228262. Neither text has a closed form or any value for
  that kernel at a bandwidth strictly between 1 and 2. The predecessor
  does describe an ODE solution of its own problem (kernel C|α|):
  cos(√2 t) in the bulk and edge zones governed by a quartic, "within"
  Sono's framework; that is the method of `extremal-note/` applied to
  another kernel.

Read and not recomputed: the degree-8 and degree-10 values of the
source's Table 2 (0.7237495018, 0.7237502555, 0.7237573823), the
"variational" limits 0.9061786, 0.9117, 0.9226 (the first agrees with my
step-function value 0.9061779), the design constants (B′, c₁, D₀, zone
slope).

## 5. The Lean development (static reading only; nothing was built)

Toolchain `leanprover/lean4:v4.33.0-rc2`; one dependency, Mathlib at
`51e6992efd06126df61a496bebf8f49482a4e129` (the pin of Johns's project
and of our `lean/ZetaGap`). The repository is a modified copy of the AF
artifact: libraries `Zeta23` (319 files, vendored and extended),
`ZetaQ` (39 files, the predecessor), `ZetaS` and `ZetaSReplay` (the
companion paper on ζ), `ZetaShell` (327 files with its root, 51,318
lines: both figures of the paper reproduced by counting), and a
`comparator/` layer.

Statements. The two theorems are stated in
`comparator/Challenge/FollowUpFamily.lean` over definitions in
`comparator/ChallengeDeps/FollowUpFamily.lean`, which imports Mathlib
only. I read both. The definitions are the expected ones: `primChars`
through Mathlib's `IsPrimitive`; zeros of `DirichletCharacter.LFunction`
with 0 < Re < 1 and T₁ < Im ≤ T₂; multiplicity `analyticOrderAt`;
the simple-on-line count as `ncard`; moduli `Finset.Icc 2 Q`;
`twin Q r ε = (log Q)^(r+ε)`. The statements are, for `r ≥ 3`, `ε > 0`
(and `0 < θ < 503/1994`, `hD : ZeroDensityInput`):
`∃ Q₀ c, 0 < c ∧ ∀ Qn : ℕ, Q₀ ≤ Qn → (P − c·rate(Qn))·famN ≤ famN0s`
with P = 7235/10⁴ and rate log log/log, resp. P = 9059137927/10¹⁰ and
rate (log Q)^(−θ). They match Theorems 1.1 and 1.2. The zero sets are
finite, so `finsum` and `ncard` are true counts; the product form is
trivially true only if the family count vanished, which it does not.
`ZeroDensityInput` is the pair `JutilaHybrid`, `MontgomeryHybrid`; both
match (J), (M) of Section 2 (constant depending on ε in the first,
existential exponent and constant in the second; ζ included as the
character modulo 1). The sha256 prefixes of the seven files that the
paper's Appendix A prints agree with the files of the tag.

Grep over all `.lean` files of the tag:

- `axiom`: no declaration (two hits inside a doc comment of a vendored
  tactic file).
- `native_decide`: no use (three hits, all in comments saying it is not
  used). Certificates use `decide +kernel` (about thirty uses in
  `ZetaShell`).
- `opaque`, `implemented_by`, `extern`, `csimp`, `unsafe`: none in the
  libraries; one `unsafe def main` in an audit script under `audit/`.
- `set_option`: `maxHeartbeats`, `maxRecDepth`,
  `backward.isDefEq.respectTransparency` (33), linter and trace options.
- `sorry` outside comments (own scanner, `scripts/sorry_decls.py`):
  29 declarations in `ZetaShell`, 4 in `ZetaQ`, 3 in `ZetaS`, none in
  `Zeta23`; the statements under `comparator/Challenge*` end in `sorry`
  by design. The 29 are the paper's "29 open statements": 20 under
  `ZetaShell/Skeleton/`, 4 in `Challenge.lean`, 2 in `Interfaces.lean`,
  3 in `Top/HeadlineReduced.lean` (dyadic and bounded-height forms).
  Among them are superseded first forms of nodes the paper says are
  proved in corrected form (`AS_pointwise`, `Z6d_counts`, `propZ`,
  `certKD`, `gallagher_L2`, `frob_row_shell`).

Dependence on the open statements. A name-based transitive scan
(`scripts/taint_closure.py`: a declaration is marked if its text
mentions a marked name) over `ZetaQ`, `ZetaShell` and
`comparator/Solution` finds exactly seven further `ZetaShell` theorems
that reach an open statement, in the same files as the 7 "derived" rows
of the shipped census (36 = 29 + 7 of 1,744 rows, which I counted in
`audit/followup/census_2026-10-03_1557.tsv`), plus eight implication
lemmas in `Top/HeadlineReduced.lean` that mention open statements only
inside `type_of%` (read; the census classes them as clean). Neither
headline (`theorem_one_prime_design`, `shell_S53_qle_reduced`), nor
the two comparator solutions, nor any of the 25 other named nodes in
`scripts/taint_closure.log`, is marked. This is a textual check: it cannot see instances, `simp` sets or
anything a build would resolve, and it does not show that the files
compile.

What is formalised, by the source's account: both theorems end to end,
Theorem 1.2 from `ZeroDensityInput`; the certificates as kernel
computations on rationals plus a proof that the real functional equals
the rational. Not formalised: (J), (M). The source's own evidence is in
`audit/followup/` (build logs, `#print axioms` outputs, the census); the
commit `4874cc0` they refer to belongs to an unpublished history.

One inconsistency inside the Lean sources: the header of
`ZetaShell/Top/HeadlineReduced.lean` (dated 3 October) says the
statement of record has an open leaf, `K2_shellZone`, "at the time of
writing"; the census of the same day lists none, and
`ShellK/L10_K2_ShellZone.lean` contains a proof. The paper warns that
doc-strings may be stale.

## 6. Dates and identifiers

| Event | Date (UTC) | Evidence |
|---|---|---|
| Repository RH-72 created | 2026-08-17 23:05 | GitHub API `created_at`; first commit `ee09b04` |
| Predecessor v0.7, "72.128%", family q ≤ Q, T = (log Q)^{3+ε} | 2026-08-17 23:14 | commit `9bd5d7d`, `paper/paper.md` dated 2026-08-17 |
| v0.8 | 2026-08-18 01:29 | commit `25f6960`; TeX and PDF at `1b27747`, 02:58 |
| Last revision of the predecessor (retitled) | 2026-08-25 04:07 | commit `d6df61c`, the one the family paper cites; 167 commits; no tag, no release |
| simple-zeros created | 2026-10-03 07:52 | API `created_at` |
| Family PDF built | 2026-10-03 11:31 | PDF metadata |
| Release commit, tag `v1.0` (lightweight) | 2026-10-03 14:22 | `c8fee8e`; `CITATION.cff` date 2026-10-03 |
| GitHub release v1.0 published; last push | 2026-10-05 06:13 | API `published_at`, `pushed_at` |

Commit dates are set by the author; the API times are GitHub's. The
release notes say the proof of the main theorem was completed in Lean on
3 October and that nothing had been published before the corrections of
that day. For comparison: this project's first deposit and Hua–Yang's
version 1 are of 17 August (single modulus); AF's version 2 with
Remark 7.2 is of 19 August; Johns's release is of 30 September.

Identifiers: none. `.zenodo.json` and `CITATION.cff` are present
(version 1.0.0), no DOI is recorded, and none was found.

Bibliography entries of the family paper that matter here: Sono, Bull.
Aust. Math. Soc. 93 (2016), 19–30 (publisher's abstract only, by the
paper's own note); Sono, J. Number Theory 271 (2025), 348–388,
arXiv:2105.07422; Chandee–Lee–Liu–Radziwiłł, Q. J. Math. 65 (2014),
arXiv:1211.6725; Alpöge–Furman, arXiv:2608.13637, "v2, 19 Aug 2026",
with the Lean repository anthropics/zeta-23-lean; Conrey–Iwaniec–
Soundararajan (arXiv:1105.1176; Crelle 681 (2013); Funct. Approx. 61
(2019)); Jutila 1977; Montgomery 1969; Bombieri, Astérisque 18;
Huxley–Jutila 1977 (not opened by the source, entry incomplete);
Devin–Fiorilli–Södergren, Algebra Number Theory 19 (2025), "Extending
the unconditional support in an Iwaniec–Luo–Sarnak family" (cited for a
density exponent; seen by the source only in part); Heath-Brown 1979;
Tao 2010; two Zenodo records of H. Yang and S. Yang on ζ (per-function
claims, not Hua–Yang's arXiv papers). Its own predecessor is cited by
repository and commit.

## 7. Errors and gaps

No error was found that affects Theorem 1.1 or Theorem 1.2.

What I checked on paper, and found correct: Lemma K.1 to K.5 and the
assembly (d) of §3 line by line, including the spacing claim behind
sup D ≤ Q², the disjointness inequality (Q − r)(Q − r′) ≥ 0, the
constants ‖D_T′‖² = 14πT³/3 and 0.72·T/K₁² of K.6 Step 1, and the
conversion to the kernel C·min(|α|, 1); the signed Farey identity
(Lemma 1) step by step; Lemma 3; the partition of the circle in the
pointwise assembly, including the spike at a/r and the hole edges (the
term at a/r itself is of relative size N log/(Q²T) and is covered by the
edge bound); the Gauss-sum reduction of the ring to primitive
characters; the sizes in Proposition Z and Lemmas 5c, 6a–6d as exponent
bookkeeping, including the balance that gives 503/1994; the transfer
from unit windows in Theorem K; the conversion 2 − B*; the threshold
log₁₀ Q ≈ 177 of its §2.5. What I did not check: Lemma 2(a) and
Lemma P beyond their structure, the proof of Proposition Z (Steps 3–5),
the design layer of §5, and everything inherited from the predecessor.

Findings, none fatal:

1. **The formal proof is unverified from outside.** Severity: not an
   error; the main gap in the evidence. The paper says so. The paper's
   proofs of the in-zone rows at λ = 1.91 rest on a re-examination of
   the predecessor (§2.5: the other parts "were not re-proved line by
   line"), so for Theorem 1.2 the Lean proof is the argument of record.
2. **The paper is not self-contained.** Theorem 1.1 is the
   predecessor's theorem with one lemma replaced; the predecessor is an
   unrefereed preprint in another repository. Repairable.
3. **(M) is not quite "as stated".** The range of α is not printed in
   Théorème 20 (Section 2). Cosmetic; the use is inside the proved
   range.
4. **Stale doc-string** in `Top/HeadlineReduced.lean` (Section 5).
   Cosmetic.
5. **Related work.** No mention of Johns, whose natural-weight
   theorems are the same extremal problem with other constants and are
   three to five days older, nor of Hua–Yang or this project. The
   source says it did not search beyond its predecessor's search.
   Cosmetic for the mathematics. Its priority sentence (§1.4) is
   confined to the unweighted family q ≤ Q and is consistent with the
   dates of Section 6; it is not a statement about families at
   polylogarithmic height in general, where this project's first
   deposit (one prime modulus) is earlier on the same day (WORKLOG,
   17 August, about 15:50 local time).
6. **Thresholds.** The bulk saving is N^{−9/12485+o(1)} against powers
   of log N with exponent near 20, and the moment floor a ≥ 3/4 has
   margin 2·10⁻⁷, so Q₀ is astronomically large and ineffective. Stated
   by the source (§1.3, §8.1). Not an error.
7. **Audit trail.** One commit, authored "Claude"; the development
   commits cited in the paper are not public; the tag is lightweight
   and there is no archived deposit. Cosmetic.

Attempts to break the Shell route that failed: a zero close to s = 1
(contributes about one pole's worth, T against T·log N, and (J) bounds
the number of such zeros in the whole hyperbolic family by
e^{𝔠X₀}); the sliver log Q + 4 < s ≤ log(QT) where the kernel exceeds
|α| (absorbed, width O(log log Q/log Q)); the top edge where the hole
is lost (integrated, relative weight 1/ℒ); the sign of Ω (handled by
taking the positive part of the density and Tao's bound); vacuity of
the Lean hypothesis (both propositions are the published statements).

## 8. Consequences for this project (recommendations)

Line numbers refer to `latex/family-theorem.tex` and
`latex/part2-note.tex` in the working tree as of this writing
(uncommitted 2.5.1 state).

1. **Prior-work text of the arXiv edition.** It should name both
   D'Souza texts, with dates, as unrefereed, AI-produced by their own
   statement, formalised by their own account and not rebuilt here:
   (i) the predecessor (first commit 17 August 2026, 23:14 UTC): 0.7212
   for the unweighted family of all primitive characters of modulus
   ≤ Q at T = (log Q)^{3+ε}, by AF's certificate and the multiplicative
   large sieve at bandwidth 1.25. On the dates above it is the earliest
   written proof known to us of a conductor-averaged statement by the
   rank–trace method at a bandwidth above 1; it precedes AF's
   Remark 7.2 by one to two days. (ii) Release
   1.0: 0.7235 with no hypothesis and 0.9059 with (J) and (M). Places:
   the Introduction, lines 129–134 ("for weighted conductor ranges a
   pair-correlation route now gives more"), which is now incomplete for
   the unweighted family; Section "Relation to prior work", after the
   Johns paragraph (lines 599–617) and in the chronology of the note of
   4 September (lines 548–570); Section "Part II outlook", lines
   2154–2159, where Johns's 0.7382 and 0.7224 stand as the
   natural-weight values.
2. **Part II statements that are outdated, none contradicted as
   mathematics.**
   - Lines 2098–2104 of the article: "an unconditional proof of that
     estimate would need zero-free-strip input". True of the
     power-saving estimate named there; no longer a fair description of
     what the certificate needs. For 1 < α < 5/3 the needed upper bound
     is obtained in the unweighted family from density theorems.
   - Lines 2178–2200 (Theorem S and "weaker than GRH in three
     independent directions"): correct as stated, but for λ < 1.882 its
     constant is below an unconditional one next door, and for λ < 5/3
     the hypothesis is, on this evidence, dispensable in the
     neighbouring family.
   - Lines 2160–2164: should say that the route of the obstruction
     analysis is avoided twice, by Johns through the weights and by
     D'Souza through density theorems.
   - `part2-note.tex`, lines 60–64 (abstract: the unconditional
     completion "is quasi-RH-hard"), 698–699 (Lemma D as "the single
     statement" separating the family from an unconditional 11/12),
     734–736 (route R2, zero density, blocked at σ near 1), 746–752,
     806–815 and 850–862. Our own record (`gevrey-family.md` §4n) shows
     why R2 was closed: the assembly there demanded a power saving, and
     near σ = 1 density gives none. D'Souza's assembly demands only
     o(1) against the diagonal, where one zero near 1 costs a factor
     1/log Q, and the log-free estimate (J) controls their number.
     Lemma D as stated (a power saving) is untouched and may well be as
     hard as we said; the conclusion drawn from it is not. This is my
     reading after one pass over §4n; whoever revises Part II should
     confirm it against our CLLR-route bookkeeping.
   - Not affected: Part I, Corollary "prime-conductor bridge" (lines
     413–435), the closed form H₂, the Gevrey and large-sieve
     appendices.
3. **`extremal-note/`.** Lines 625–627 say the preprint was read "in
   part". It has now been read in full: it has no closed form and no
   value for min(|α|, 1) at a support strictly between 1 and 2. Worth
   adding: the predecessor (August 2026) prints p(2) to ten digits
   numerically and describes the ODE structure of its own C-penalised
   problem. Also relevant to the note's conditional proposition for the
   weights (1 − q/Q)²: the source's Lean library carries the local
   density lemma for (1 − q/Q)²·q/φ(q) and states no theorem for it;
   if its Shell route is run for those weights the result would exceed
   our conditional 0.8412. That is a risk to the proposition's
   interest, not to its truth.
4. **A rebuild.** The toolchain and Mathlib pin are the ones we already
   have built. The source's own log gives 70 minutes on 4 CPUs for
   everything except the ζ replay. A rebuild with our own axiom file,
   as in `johns-assessment/` Section 2, is the one check that would
   turn Section 5 from reading into evidence, and the source lists it
   as its open problem 2. It means running third-party build code and
   needs Fredrik's decision.
5. **Devin–Fiorilli–Södergren (2025)** should be opened before Part II
   is rewritten: by its title it extends an unconditional support in a
   family of Dirichlet L-functions, and the source cites its Theorem 4.1
   for a density exponent. I have not read it and cannot say whether it
   is a precedent for replacing a zero-free strip by density estimates.
6. **Writing to the author.** Nothing here obliges it: there is no
   error to report. If a letter is wanted, the verifiable content is:
   the independent exact recomputation of the three certificates and of
   the side conditions; the two points of Section 7 (items 3 and 4);
   the existence of Johns's paper and the identity of the two
   functionals; the closed form p(β), which gives exact values where
   his §8.2 has decimals, for instance p(2) and the pure-bandwidth
   values below 5/3; and, if item 4 is done, the rebuild.

A check of correctness is not a prior-art check. I did not search for
earlier unconditional results on the pair correlation of Dirichlet
families beyond support 1, so "first" in item 1 means first among the
texts in this project's record. Conversely, nothing here bears on
whether D'Souza's results anticipate anything this project claims as
new: our Part I family and the closed form p(β) are not in his texts.

## Not done

- No build, no `#print axioms`, no kernel replay. Every formal claim of
  Section 5 beyond grep and reading is the source's.
- The predecessor preprint: only the abstract, Theorem 1, §11 and one
  script were read. Its §§4–10, on which Theorem 1.1 and the in-zone
  part of Theorem 1.2 rest, were not.
- Lemma 2(a), Lemma P and Proposition Z were not verified line by line;
  the design layer (§5: moments in the eventual form, Gevrey gate, ends
  constant 0.52, existence of the design) was read, not checked.
- The comparison of H1–H6 with Alpöge–Furman's text was not made.
- Montgomery's 1969 paper, Huxley–Jutila, Tao's note, Gallagher's two
  papers, Sono's and CLLR's papers were not opened for this assessment;
  of Jutila and Bombieri only the statement pages were read.
- The numerical optima of Section 4 are floating-point step-function
  values, not proved bounds; the non-claimed values of the source's
  tables were not recomputed.
- The companion paper on ζ in the same repository (0.676102666 simple,
  0.838051333 distinct, by its abstract) was not read.
- The PDF was compared with the TeX only at the abstract and the two
  theorems.
- Whether GitHub served the release before 5 October 06:13 UTC, and
  whether the repository was public from 3 October, cannot be decided
  from the API fields I read.
- Could not decide: whether the three open requirements of our
  obstruction analysis were artifacts of the CLLR route (Section 8,
  item 2); whether the Shell argument extends to the CLLR weights (the
  library's third family suggests the weights q/φ(q)·w(q/Q) are within
  its reach; nothing is claimed); whether D'Souza and Johns worked
  independently (the texts do not cite each other; that is all I know).
- Python: the scripts were run with `/usr/bin/python3 -I`; mpmath and
  numpy are in the per-user site directory, which `-I` removes from the
  path, so `dsouza_constants.py` appends that one directory explicitly.
  It reads no file. The two scanners read the clone and import nothing
  outside the standard library.
