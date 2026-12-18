# PRIME-SIDE — porting the prime side to the symplectic family: deep feasibility study

**Date: 24–25 Aug 2026.**
**Status: SCOPING ONLY / CANDIDATE. Nothing below enters any article, plan,
or letter until it survives an independent hostile pass. Every mathematical
derivation in this file is agent-produced candidate mathematics (house rule);
every literature statement is labeled VERIFIED (primary source fetched and
read), SECONDARY (named quoting source), or UNVERIFIED.**

**Commission:** determine what replaces the prime side of Paper 1
(`latex/family-theorem.tex`: Lemma 4.2 orthogonality, Lemma 4.4 congruence
anatomy, the (R1)–(R6) reduction) when the unitary family {χ mod q, q prime}
is replaced by the symplectic family {χ_d : |d| ≤ D fundamental}, and deliver
an honest verdict on whether Paper 3's prime side is assemblable, one-lemma
away, or blocked.

**Inputs read:** `latex/family-theorem.tex` (setup ~190–230; certificate
950–1130; tail 1160–1400; trace/second moment 1415+; Lemma 4.2 area and
Lemma 4.4 at tex:1726–1990; assembly 1993+; reduction (R1)–(R6)),
`g2-weight-import.md` (the (5.10) weight derivation, per-pair constant bL/π,
M-currency), `experiment-height-axis/VERDICT-ZONE-D.md` (the J1 currency
resolution: case (iv) costs O(1) per character in certificate units after
the a²L² Gram normalization), `the-landing.md` §1f/§3 (the empty symplectic
cell; the ALS claim to be re-verified here). Literature verified by two
parallel research agents against primary sources (arXiv PDFs, Acta Arith.
at matwbn/impan); details and URLs in §8.

---

## 0. Executive summary

1. **The exact analogue exists and is classical at the orthogonality layer.**
   Lemma 4.2 (exact group orthogonality) is replaced by Soundararajan's
   Poisson formula for quadratic character sums (Lemma S1 below): the main
   term survives exactly on perfect squares n = □ with density
   κ(n) = Π_{p|n} p/(p+1), plus a Gauss-sum dual. Verified verbatim
   (Sound 2000, Lemma 2.6 + Lemma 2.3; Granville–Soundararajan 2003,
   Lemma 4.1 and p. 1014). Lemma 4.4's four congruence cases are replaced
   by a two-way anatomy: the square classes mn = □ (benign, fully computed
   here) and the non-square block (the entire difficulty).

2. **The square-term problem resolves cleanly: the moment functional does
   NOT change.** The m = n diagonal reproduces Montgomery's Λ(n)²/n sum
   with coefficient κ(n) = 1 + O(1/p) per prime power, perturbing
   m(λ) = 1/λ + λ/3 by a relative O(1/L²). All extra square classes
   (m = n product-frequency; same-prime skew pairs; square×square pairs)
   cost O(1) absolute in certificate units — the exact analogue of the
   verified J1/case-(iv) finding. The symplectic symmetry type is a
   central-point phenomenon; windows at height T = (log D)^{2+ε₀} see
   unitary statistics, and H(λ) = 2 − 1/λ − λ/3 survives unchanged.
   (One caveat at λ > 1/2: dual "swap" main terms — see §3.4.)

3. **The dual sum halves the bandwidth.** Real characters cannot separate
   m from n: χ_d(m)χ_d(n) = χ_d(mn) always, so the second moment's
   effective modulus is mn ≤ X², quadratic in the polynomial length, where
   Paper 1's was the fixed q. The unitary endgame condition X < q/2
   (classes empty) corresponds here to X² < D (dual empty): **λ < 1/2**.
   Unconditionally the second moment is assemblable for λ < 1/2 − ε and,
   at current technology, for no λ > 1/2 + o(1).

4. **The certificate turns positive only at λ > 3 − √6 ≈ 0.5505** (flat
   profile; ≈ 0.5502 Montgomery–Taylor — the wall's location is
   profile-robust). So the unconditional range λ < 1/2 and the positivity
   threshold λ* ≈ 0.55 leave a gap of D^{0.101} in required average
   cancellation. **The machine does NOT avoid the asymptotic-large-sieve
   wall: Paper 1's escape was the group structure of the unitary family,
   and the quadratic family has no group structure.** This is the study's
   single most important finding (§5).

5. **Verdict (§6): (c) for the 2/3 headline — blocked by the same wall
   that blocks everyone — with the wall now localized, parameterized, and
   partially outflanked.** Three concrete products survive: (i) an
   unconditional fallback theorem candidate at λ = 1/2 − ε (distinct-zero
   proportion ≥ 5/12 − ε in polylog windows — the first window statement
   of any kind in the symplectic family, per the landing's verified empty
   cell); (ii) a conversion table λ ↦ H(λ) turning any future bilinear
   progress into a proportion; (iii) a GRH-conditional route to the full
   2/3 whose content (simplicity) survives conditioning. The wall itself
   has been breached since 2022–24 for divisor-type and Hecke coefficients
   (X. Li, Invent. Math. 2024; Shen–Stucky 2024 — verified); what is
   missing is precisely the Λ-coefficient analogue, and the reason it is
   missing is structural (Λ-duals meet 1/L, not ζ-shifts; §5.4).

---

## 1. Setup, family, and currencies

**Family.** Take Soundararajan's even family: d odd, positive, squarefree,
d ≍ D, χ_{8d} = (8d/·) real primitive of conductor 8d, χ_{8d}(−1) = +1
(VERIFIED, Sound 2000 §1). Family size ≍ (4/π²)·D·(smooth weight mass).
A smooth dyadic weight Φ(d/D) is used throughout (the machine may choose
its family weight; sharp cutoffs are recovered by summing dyadic pieces —
standard). All characters share parity: Paper 1's parity resolution (R6)
trivializes. There is no principal character in the family and no pole
(L(s, χ_{8d}) entire), so the source paper's Π_X density is absent exactly
as in Paper 1. The prime p = 2 drops out of all prime sums (2 | 8d), an
absolute O(1) cost analogous to Paper 1 dropping n = q^j.

**Window and normalization.** As in Paper 1 with q ↝ conductor 8d ≍ D:
T := (log D)^{2+ε₀}, l := log(DT/2π), λ ∈ (0,1), L := λl, X := e^L = (DT/2π)^λ,
Gabor lattice τ_k = T + 2πk/L, Ĝ_d := G_d/(aL²). Within a dyadic d-range
the density log(8d·τ/2π) varies by O(1) across the family — absorbed in
the o(1)'s exactly where Paper 1 absorbs the ℓ₁-vs-l discrepancy
(lem:diag, the m(λ₁) device). [CANDIDATE — bookkeeping, believed routine.]

**Currencies (the J1 lesson, applied from the start).** Every display
below declares its currency:
- **M-currency**: the unnormalized ∬ Φ(τ−τ′)² ν_d(τ)ν_d(τ′) object;
  main term ≍ T L³. Per-pair weights (g2-weight-import.md, derived):
  ratio pair (bL/π)·min(T, 2/|log(m/n)|); product pair (bL/π)·2/log(mn).
- **Certificate currency**: M/(a²L²); budget for all off-diagonal error
  is o(avg N) = o(Tl/2π).
The conversion is the a²L² ≈ λ²l² Gram normalization
(VERDICT-ZONE-D, hostile-verified twice).

**The prime density.** Per discriminant, the explicit formula gives
P_{X,d}(τ) = −(1/π) Σ_{n ≤ X} a_n χ_{8d}(n) cos(τ log n), a_n := Λ(n)/√n.
Because χ_{8d} is real there is no χ vs χ̄ distinction: expanding
P(τ)P(τ′) yields, for every pair (m,n), BOTH the ratio frequency
(n/m)^{iτ′} and the product frequency (mn)^{iτ′}, each carrying the same
coefficient χ_{8d}(mn). This one line is the structural rupture with
Paper 1 and drives everything in §4.

---

## 2. Deliverable 1 — the exact analogues of Lemma 4.2 and Lemma 4.4

### 2.1 Lemma S1 (quadratic orthogonality; replaces Lemma 4.2 / lem:chars)

**Statement (assembled; each ingredient VERIFIED as marked).** Let
c_ν := avg*_d χ_{8d}(ν) denote the smoothly weighted family average,
ν odd. Then:

(i) **Square main term.** If ν = □ then
c_ν = κ(ν)·(1 + o(1)), κ(ν) := Π_{p|ν, p odd} p/(p+1).
[VERIFIED at the level of the underlying identity: Sound 2000 Lemma 2.3(ii)
gives G_0(ν) = φ(ν)·1_{ν=□}; GS 2003 p. 1014 gives the fundamental-
discriminant count Σ*_{|d|≤x}(d/m²) = 2x(6/π²)Π_{p|m} p/(p+1) +
O(x^{1/2+ε}d(m)). Empirically corroborated in this study to 4 decimals:
avg = 0.74998 vs κ = 3/4 at ν = 9; 0.62503 vs 5/8 at ν = 225, over
81,054 discriminants — §7.6.]

(ii) **Non-square, Poisson form.** For ν ≠ □, with smooth F supported in
(1,2) and the Möbius-truncated squarefree detection at level Y
(Sound's M_Y device),
S_M((d/ν); F) = (1/2ν)(2/ν) Σ_{α≤Y, (α,2ν)=1} (μ(α)/α²)
Σ_{k≠0} (−1)^k G_k(ν) F̃(kX_fam/(2α²ν)),
where |G_k(p^β)| obeys Sound Lemma 2.3(ii) (in particular G_k(ν) = (k/ν)√ν
for ν squarefree) and F̃ is the modified Fourier transform. [VERIFIED
verbatim: Sound 2000 Lemma 2.6 + Lemma 2.3.] Consequences:
- with a Gevrey-2 family weight F (this project's own window technology),
  the dual is superpolylogarithmically negligible whenever
  ν ≤ (D/α²)·e^{−2 log log D − O(1)} — in particular, for every
  ν ≤ D^{1−δ}, the entire α ≤ D^{δ/4} range contributes nothing beyond
  the square main term. [CANDIDATE — computed §7.3.]
- **pointwise bound, all ν ≠ □:** Σ*_{|d|≤x} (d/ν) ≪ x^{1/2}ν^{1/4}(log ν)^{1/2}.
  [VERIFIED — this is Granville–Soundararajan, GAFA 13 (2003), Lemma 4.1.
  ATTRIBUTION CORRECTION: this bound is routinely misattributed to Jutila
  1981; GS prove it (Pólya–Vinogradov + squarefree detection) and it is
  not in the secondary-source record of Jutila's paper. Nontrivial only
  for x ≥ √ν·log ν, i.e. ν ≤ D²/log².]

(iii) **Average form (upper bounds only).** Heath-Brown's quadratic large
sieve: Σ*_{m≤M} |Σ*_{n≤N} a_n (n/m)|² ≪_ε (MN)^ε (M+N) Σ|a_n|², both
variables odd positive squarefree; general n via Corollary 2 with the
square-pair correlation Σ_{n₁n₂=□}|a_{n₁}a_{n₂}| on the right. [VERIFIED —
Acta Arith. 72 (1995), 235–275, Theorem 1, Corollaries 1–4, read at
matwbn.] **The (MN)^ε is not removable to date**: the current record
constant is exp₄(Cε^{−1}) (Liu, arXiv:2505.09637, Acta Arith. accepted —
VERIFIED), so even the optimized loss is exp(C log X/log₄ X) —
super-polylogarithmic. In this machine's polylog budget the ε-loss is
therefore FATAL wherever the bound must resolve a main term, and
admissible only in error blocks that carry their own power saving.

**Contrast with Lemma 4.2.** Paper 1's identity is exact, loss-free, and
its off-diagonal support (the congruence classes) is SPARSE. S1's main
term is approximate, its "class" (the squares) is unavoidable at every
scale, and its error is a dual sum whose length ν/D grows with the pair
size. There is no regime in which S1 becomes exact — the symplectic
family has no analogue of "the classes are empty below the conductor."

### 2.2 Lemma S2 (class anatomy; replaces Lemma 4.4)

The pairs (m,n) ∈ [1,X]², m,n prime powers, split by ν = mn:

| Paper 1 (unitary) | here (symplectic) | weight | cost, M-currency | cost, certificate |
|---|---|---|---|---|
| diagonal m = n (χχ̄) | **A1**: m = n, ratio freq. | (bL/π)(T−|x|) | main: m(λ)·avg N·a²L² | m(λ)·avg N — THE MAIN TERM |
| case (iv) diagonal m=n, mn≡±1 | **A2**: m = n, product freq. | (bL/π)/log n | ≤ bL²/π·(1+o(1)) | ≤ b/(πa²) ≈ 0.32 absolute |
| — (no analogue) | **A3**: m = p^a, n = p^b, a≠b, a≡b (2) | O(L) per pair | O(L) | O(1/L) |
| — (no analogue) | **A4**: m,n distinct-prime squares | min(T,2/|log(m/n)|) | O(L² log T) | O(log T) |
| cases (i)–(iii): m ≡ ±n (q), sparse | **B**: mn ≠ □ — DENSE, all remaining pairs | both weights | see §4 | see §4 |
| case (iv) off-diagonal mn ≡ ±1 | (absorbed in B) | | | |

[A2–A4 costs: CANDIDATE, computed in §7.2. A2 uses Mertens
Σ_{p≤X} log p/p = L + O(1); its certificate cost b/(πa²) → 1/π is the
exact symplectic analogue of the J1 finding — case (iv) cost O(1) per
character in certificate units — and of Hua–Yang's O(1)-per-character
parity.]

**The certificate-consumed statement (the needed Lemma S3).** Define, in
M-currency divided by the weight prefactor,
B(D,X,T) := Σ_{m,n ≤ X, mn ≠ □} Λ(m)Λ(n)(mn)^{−1/2} |c_{mn}|
· [min(T, 2/|log(m/n)|) + 2/log(mn)].
The certificate requires
**(bL/π)·B = o(TL³) in M-currency — equivalently B = o(TL²) —
equivalently (b/(πa²L))·B = o(avg N) in certificate currency.**
This single display is what replaces the entire four-case counting of
Lemma 4.4. Its status as a function of λ is the subject of §4.

---

## 3. Deliverable 2 — the square-term problem

### 3.1 The diagonal: m(λ) survives

The A1 diagonal is Σ_n Λ(n)²/n · κ(n) · g(log n)-weights with
κ(p^a) = p/(p+1). The perturbation against Paper 1's coefficient-1
diagonal is Σ_p (log p)²·[1/p − 1/(p+1)]·(bounded weights)
= Σ_p (log p)²/(p(p+1))·O(T-weights); the prime constant is
Σ_p (log p)²/(p(p+1)) = 0.6285 (computed, §7.6), an absolute O(T)
against a main term ≍ TL²: **relative O(1/L²)**. The moment functional
is m(λ) = 1/λ + λ/3 unchanged, hence H(λ) = 2 − 1/λ − λ/3 unchanged,
hence the achievable constant at λ → 1 is the same 2/3 (and 0.6725… for
the Montgomery–Taylor profile). [CANDIDATE]

### 3.2 The extra square classes are the symplectic signature — and they are O(1)

A2 (the product-frequency diagonal): weight (bL/π)·2/log(n²) = (bL/π)/log n,
coefficient κ(n²) = κ(n); Σ_{n≤X} Λ(n)²/(n log n) = Σ_{p≤X} log p/p + O(1)
= L + O(1) (Mertens). M-currency ≤ (b/π)L²(1+o(1)); certificate
b/(πa²) ≈ 0.32 absolute — relative to avg N ≍ Tl/2π this is ≈ 2/(Tl) → 0.
A3 (same-prime skew, e.g. (p, p³)): |log(m/n)| ≥ 2 log p, minimal mass at
p^{(a+b)/2} ≥ p²: Σ_p (log p)²/p²·O(L) = O(L) M-currency
(Σ_p (log p)²/p² = 0.7416, computed). A4 (square×square, distinct
primes): the near-diagonal r ≈ s counting of §7.2 gives O(L² log T)
M-currency. All three: o(1) certificate-relative. [CANDIDATE, §7.2]

### 3.3 The first moment (trace) square terms

In the trace, squares n = p^{2j} carry the non-decaying coefficient κ but
meet the lattice-oscillation weight |∫ S(τ) n^{−iτ} dτ| ≤
(2π/L)·|Σ_{k<d} n^{−iτ_k}| ≤ min(T, π/min(log n, L − log n)) (geometric
sum; derivation §7.1). Total square contribution to the trace:
O(log(TL)) absolute against avg N ≍ Tl — relative O(log T/(Tl)).
[CANDIDATE] **Interpretation:** the term that at the central point
produces the symplectic one-level deficit −(1/2)1_{[−1,1]} in
Katz–Sarnak's Ŵ_Sp (VERIFIED shape: Özlük–Snyder 1999, Cor. 2 — the
density 1 − sin(2πα)/(2πα) under GRH with support [−2,2]) is, at height
T, suppressed to O(1) zeros' worth per window of ≍ Tl zeros. The
symmetry type is a central-point phenomenon; polylog-height windows see
unitary statistics. This is the quantitative content of "the symplectic
family does not change the functional."

### 3.4 The one caveat: swap terms at λ > 1/2 (UNKNOWN)

For λ < 1/2 the dual in S1 is negligible and §§3.1–3.3 are the whole
story: m_Sp(λ) = m(λ)(1 + o(1)) rigorously (modulo §4's tail work). For
λ > 1/2 the dual contains k = □ ≠ 0 terms which, in the moment
literature, assemble into SECONDARY MAIN TERMS, not errors (Sound 2000's
P₂; Conrey–Rodgers' "1-swap" terms, which they note arise for length
η > 1, i.e. λ > 1/2 — VERIFIED). If the Λ-coefficient analogue of these
swap terms is main-sized and positive, m_Sp(λ) > m(λ) and H degrades.
Universality (§3.3's mechanism: every swap term carries a product or
ratio frequency meeting the τ-window oscillation) predicts they are
o(1)-relative at T → ∞; this study could not settle it, and any λ > 1/2
route — including the conditional one — must compute them. Labeled
**UNKNOWN — must-check**; it is part of task S5, not a separate wall.

---

## 4. Deliverable 3 — the dual sum, quantitatively

### 4.1 The λ-halving mechanism

In Paper 1 the χχ̄-block evaluates characters at m·n̄ mod q: the
off-diagonal lives in congruence classes mod q, and q is BOTH the family
size and the class modulus. Sparseness of classes on [1,X]² holds up to
X ≈ q, and X < q/2 empties them entirely. Here χ_d is real: every block
evaluates χ_d(mn), and the Poisson dual for the pair (m,n) has effective
length mn/D ≤ X²/D. The family size is D but the effective modulus is
**mn ≤ X² — quadratic in the polynomial length.** The analogue of
Paper 1's decisive X < q/2 is therefore X² < D, i.e. **λ < 1/2**: the
regime where the dual sum is empty (superpolylog-negligible with the
Gevrey family weight, §7.3). Paper 1 rode exact orthogonality all the
way to λ → 1; the symplectic family loses half the bandwidth at the
same technology level. [CANDIDATE — the study's central structural
observation.]

### 4.2 Range table (all rows CANDIDATE computations over VERIFIED inputs)

Budget: B = o(TL²) (§2.2). Trivial bound (no cancellation, |c_ν| ≤ 1):
B ≈ 4XL·log(TL) — the budget is met with no arithmetic input only for
X ≲ TL², i.e. λ = O(log log D/log D). The family average must supply a
saving of essentially X/(TL²) ≈ D^λ.

| range | dual status | what closes it | outcome |
|---|---|---|---|
| λ < 1/2 − ε (ν = mn < D^{1−2ε}) | negligible per ν (Gevrey F); binding sub-problem is the squarefree-detection tail | Sound's M_Y/R_Y device: his Prop. 1.1 (remainder M^{j/2}/X^{1/2−ε}) and Prop. 1.3 (per-l remainder l^{1/2+ε}Y^{1+ε}/X^{1/2−ε}, l₁l₂ ≤ D^{1−2ε}) handle arbitrary-coefficient products to total length D^{1−ε} — VERIFIED as his statements; the port to Λ²-coefficients with τ-window weights is task S4 | **assemblable**; second moment = m(λ)·avg N·(1+o(1)) |
| λ = 1/2 ± o(1) | marginal: dual length D^{2λ−1} = D^{o(1)}; T-window buys exactly λ ≤ 1/2 + (log TL^c)/(2 log D) | nothing more needed, nothing more available | boundary; H(1/2) = −1/6 < 0 |
| 1/2 < λ < λ* = 3−√6 ≈ 0.5505 | dual live, length up to D^{0.101} | GS pointwise gives D^{(3λ−1)/2} too little; HB-LS ε-loss fatal (Liu, VERIFIED); needed: square-root cancellation on ν-average | dead zone anyway: H(λ) ≤ 0 |
| λ* < λ < 1 | dual length D^{2λ−1} up to D | needed: |c_ν| ≪ ν^{−1/2+o(1)} on average over ν = mn with Λ⊗Λ weights — ALS-grade; see §5 | **blocked unconditionally**; any progress to level ν ≤ D^{2λ} yields proportion H(λ) |
| λ → 1 (ν → D²) | full CR regime | Lindelöf (d-aspect, incl. imprimitive) per CR Thm 1, η < 2 ⟺ λ < 1; for Λ-coefficients GRH-for-the-family is the natural hypothesis (§5.4) | **conditional 2/3** (modulo §3.4's swap check) |

Conversion table (the wall parameterized): H(0.5505) = 0⁺,
H(0.6) = 2/15 ≈ 0.133, H(2/3) = 5/18 ≈ 0.278, H(0.75) ≈ 0.417,
H(0.9) ≈ 0.589, H(1⁻) = 2/3. Distinct-zero certificate (3 − m(λ))/2:
positive from λ > (9−√69)/2 ≈ 0.3467; value 5/12 ≈ 0.4167 at λ = 1/2.

**Note the gate:** the fallback theorem needs λ > 0.3467. The lazy
pointwise route (GS Lemma 4.1 summed over pairs) proves the second
moment only to λ ≤ 1/3 — BELOW the gate. It is Sound's tail technology
(row 1) that clears 0.3467 and reaches 1/2 − ε; task S4 is therefore
not optional bookkeeping but the gate to any unconditional Paper 3.

### 4.3 The trace (first moment) for completeness

Non-square n ≤ X enter the trace with |c_n| against a_n and O(1)-ish
τ-weights. GS pointwise: error ≈ D^{3λ/4−1/2}L² — fine for λ < 2/3.
Beyond: α-decomposition + Cauchy–Schwarz + HB-LS on the tail gives
≈ X^{1/2+ε}D^{−1/2}L — fine for every FIXED λ < 1 (the ε absorbed by
the power saving). Corroborated by the literature: the best unconditional
one-level-density support for this family is exactly (−1,1)
(Fiorilli–Parks–Södergren, Compositio 153 (2017), Thm 1.3 — VERIFIED),
i.e. single-sum range ν < D, matching λ < 1; support (−2,2) needs GRH
(Özlük–Snyder 1999 — VERIFIED). At the endgame λ(D) = 1 − 1/log log D
the HB-ε and the saving are at breakeven scale (both
exp(±c·log D/log log D)); with Liu's exp₄(C/ε) constant this is
UNRESOLVED but immaterial: the second moment binds first. [CANDIDATE]

### 4.4 Comparison with the number-field Paper-1 endgame

| | Paper 1 (unitary) | Paper 3 (symplectic) |
|---|---|---|
| orthogonality | exact (group average) | approximate (Poisson; dual Gauss sums) |
| off-diagonal support | 4 sparse congruence classes mod q | squares (benign) + ALL non-square pairs (dense) |
| decisive regime | X < q/2: classes EMPTY | X < D^{1/2}: dual EMPTY |
| bandwidth reachable | λ → 1 (endgame) | λ → 1/2 (same technology) |
| binding error | standalone (log qX)³, rate 16π(log q)^{−ε₀} — and even that is an a²L² over-charge (J1) | the non-square block B at rate D^{2λ−1}/polylog — a POWER, not a log-power |
| why | class modulus q = family size, linear in conductor | effective modulus mn ≤ X², quadratic in length: real characters cannot separate m from n |

---

## 5. Deliverable 4 — the ALS question

### 5.1 The landing's claim, independently re-verified and corrected

Claim (the-landing.md §3): "everyone's route goes through an asymptotic
large sieve for quadratic characters, which does not exist
unconditionally (Conrey–Rodgers need Lindelöf, length < 2)."

Verification against the primary source (arXiv:2208.01783, v2, full text
read; now Math. Z. 311 (2025)): **substantially CONFIRMED, with three
precisions.** (i) CR treat FIRST moments of divisor-coefficient (τ_A)
polynomials over Soundararajan's 8d-family, length N = D^η, 1 < η < 2,
under "the Lindelöf Hypothesis for the functions L(s,χ_d)" in the
d-aspect, needed also for imprimitive χ_{8d} inside the squarefree
sieve. Their η < 2 corresponds to our pair range ν = mn < D², i.e.
λ < 1: exactly the endgame. (ii) CR state NO unconditional η-threshold
anywhere — the landing's implicit "unconditionally nothing beyond
trivial" is an inference, not their statement. (iii) CR do not frame
quadratic families as harder than the CIS/ALS setting; they list
Sound's Poisson formula, the ALS, and the Petersson formula as parallel
sources of "1-swap" terms. So: no unconditional ALS-grade input for
real characters exists in the literature; the conditional substitute is
CR's Lindelöf route. [VERIFIED]

### 5.2 Which step of Paper 1 would have needed an ALS

Trace the machine: the certificate (rank–trace, inertia, tail) is
character-blind. The prime side consumes exactly two family facts:
the averaged trace (Step 3 of lem:trace) and the averaged second
moment's off-diagonal (steps (R1)/(R5) feeding lem:offdiag). In a
conductor-AVERAGED unitary family (CIS 2013, CKLT 2026) both facts
come from the ALS, because primitive characters across moduli have no
exact orthogonality. Paper 1 avoided this by fixing ONE modulus: the
family is the full dual group of (Z/q)*, orthogonality is an identity,
and the entire "large sieve" content collapses into Lemma 4.2's
finite-group Fourier analysis. **The escape was the group structure —
a unitary-specific accident, not a property of the machine.**

### 5.3 The plain answer

The quadratic family {χ_d} carries no group structure in d. Its
orthogonality substitute (S1) is approximate with a dual whose length
grows quadratically in the polynomial length. At every λ > 1/2 + o(1)
the certificate's second-moment input demands average square-root
cancellation in c_{mn} over ν = mn up to D^{2λ} — which is precisely
asymptotic-large-sieve-grade information for real characters.
**Yes: this machine, ported to the symplectic family, needs an
ALS-like input after all.** The needed input is genuinely weaker than
a full ALS — one coefficient sequence (Λ⊗Λ), one-sided (upper bound
with constant m(λ) + o(1)), and, for bare positivity, only
ν ≤ D^{1.101} rather than D² — but it sits in the same difficulty
class, and nothing in the certificate layer, the Gevrey tail, or the
currency bookkeeping circumvents it. This is the single most valuable
finding of the study, and Paper 3's introduction would have to say it
plainly (the landing anticipated the referee question "what replaces
the ALS" — the answer is: for λ < 1/2, Poisson; beyond, nothing yet).

### 5.4 The precise shape of the wall — and where it has already cracked

Why divisor coefficients pass and Λ does not: after Poisson, dual
k-sums against SMOOTH/divisor-type n-variables resolve into shifted-ζ
Dirichlet series (Estermann/Hurwitz structure) — evaluable
unconditionally; this is how the symplectic moment literature advances
(Sound 2000 third moment X^{11/12+ε}; Young; Shen; and now
**unconditionally at full length: X. Li, "Moments of quadratic twists
of modular L-functions", Invent. Math. 237 (2024), 697–733,
arXiv:2208.07343 — the second moment of GL(2) quadratic twists,
unconditional, via a prime-square-inflated large sieve with log-only
losses for Hecke coefficients; and Shen–Stucky, arXiv:2402.01497 —
the unconditional fourth moment of quadratic Dirichlet L-functions,
a symplectic family at divisor-coefficient pair range ≈ D², error
X(log X)^{6+ε} against main X(log X)^{10}. Both VERIFIED.**) For
Λ-coefficients the same dual resolves into L′/L- or 1/L-values of the
real characters (k/·) near the half-line — objects controlled by GRH
(not by Lindelöf alone), unconditionally hostage to possible zeros, with
the Siegel-zero shadow over any uniformity in k. That is the wall's
mechanism, and it is the same mechanism CR sidestep by assuming
Lindelöf and restricting to τ_A.

**The identified (b)-candidate route (UNKNOWN — flagged, not endorsed):**
decompose Λ by Heath-Brown's identity into divisor-type convolutions
with short μ-factors; run Li's inflated large sieve / Shen–Stucky dual
evaluation on the divisor-type parts, leaving short 1/ζ-partial-sum
twists to control at polylog level. Whether the μ-pieces' dual sums
(real-character-twisted, moduli to D^{0.1+}) can be closed
unconditionally — against the Siegel shadow — is exactly the research
question. Li's own method note (uniqueness of m·p² factorizations
preventing log-losses) is the closest existing tool. No confidence is
expressed here; a confidently wrong "this is doable" would be the
expensive error.

---

## 6. Deliverable 5 — feasibility verdict

### 6.1 Ranked list of what must be proved

| # | task | difficulty | who has done something like this |
|---|---|---|---|
| S1 | Quadratic orthogonality lemma, κ-density + Gevrey-weighted dual, fundamental-discriminant bookkeeping | LOW — exists in parts | Sound 2000 Lemma 2.3/2.6 (VERIFIED); GS 2003 Lemma 4.1 + p. 1014 (VERIFIED) |
| S2 | Square-class anatomy A1–A4 (the Lemma-4.4 analogue, benign half) | LOW — elementary, this study §7.2 sketches it | Paper 1's cases (i)–(iii) style; Montgomery diagonal; Mertens |
| S4 | Second moment asymptotic at λ < 1/2 − ε: Poisson main term + Sound's M_Y/R_Y tail machinery ported to Λ² coefficients and τ-windows | MODERATE — the gate for any unconditional theorem (needs λ > 0.3467) | Sound 2000 Props 1.1–1.3 (VERIFIED statements); Jutila 1981 second moment (SECONDARY: D log³D + O(D(log D)^{5/2+ε})); Sono 2020 (SECONDARY, smoothed √-error) |
| S4′ | Trace at fixed λ < 1 (α-decomposition + HB-LS tail); endgame λ(D) → 1 uniformity | LOW–MODERATE; endgame uniformity UNRESOLVED (HB-ε vs saving at breakeven; Liu's exp₄ constant) | FPS 2017 Thm 1.3 unconditional support (−1,1) (VERIFIED) |
| S5 | THE WALL: the non-square block at λ > λ* = 0.5505 — average square-root cancellation for Λ⊗Λ against real characters, ν ∈ (D, D^{2λ}], polylog-loss-free, plus the §3.4 swap-term evaluation | OPEN / RESEARCH-HARD | unconditionally: nobody for Λ; cracked for Hecke coefficients (Li 2024) and divisor coefficients (Shen–Stucky 2024); conditionally: CR 2025 (Lindelöf, τ_A); Sound–Young 2010 (GRH, GL(2)) — all VERIFIED |

### 6.2 Overall verdict

**For the full Paper-1-analogue headline ("2/3 of zeros simple and on
the critical line, averaged over quadratic characters, in polylog
windows, unconditionally"): (c) — blocked by the same wall that blocks
everyone else's route to on-line proportions in this family.** The
machine does not dodge the quadratic-ALS obstruction; it needs it at
every λ past 0.5505, and its unconditional reach stops at 1/2. The gap
is a genuine power of D (D^{0.101} at the positivity threshold), not a
refinement.

But the study returns three assets that a bare "(c)" would hide:

1. **An unconditional fallback theorem candidate (assemblable: S1 + S2 +
   S4 + the ported certificate).** At λ = 1/2 − ε the distinct-zero
   certificate gives avg(s₁+s₂+p)/avg N ≥ (3 − m(λ))/2 − o(1) → 5/12 − ε:
   a positive-proportion multiplicity statement (average multiplicity
   ≤ 12/5) for the quadratic family in polylog windows — per the
   landing's verified empty cell, the FIRST window-proportion statement
   of any kind in a symplectic family in the number field case. Weaker
   than on-line/simple, but new, and honest about why: it is exactly
   what survives on the near side of the wall.
2. **The wall, parameterized.** Any future unconditional bilinear
   estimate at pair range D^{2λ} converts immediately to a
   simple-on-line proportion H(λ) = 2 − 1/λ − λ/3 (table §4.2). The
   machine turns partial ALS progress into partial theorems — no other
   route in the literature has this property at polylog height.
3. **A conditional Paper 3 remains coherent.** Under GRH for the
   quadratic family (the hypothesis Λ-duals need; Lindelöf suffices
   only for the τ_A surrogate), λ → 1 opens and the full 2/3 follows —
   IF the §3.4 swap terms are confirmed subleading (universality
   predicts yes; must be computed). Simplicity is not implied by GRH,
   so the conditional theorem retains content. Difficulty: MODERATE,
   Sound–Young-style shifted-moment technology.

Secondary observation for the program map: over F_q(t) the wall is
absent (Weil's RH supplies the character-sum cancellation), and
Bui–Florea's hyperelliptic-ensemble 0.6725 — the Montgomery–Taylor
constant, obtained there by one-level density + pair correlation —
already sits at this machine's ceiling. A function-field Paper 3′ could
run the machine at λ → 1 unconditionally; that cell is adjacent-occupied
but method-open (the landing, §1f — VERIFIED rows).

---

## 7. Appendix: derivations (all CANDIDATE — this study, 24–25 Aug 2026)

### 7.1 The lattice-oscillation weight (first moment)

∫ S(τ) n^{−iτ} dτ with S(τ) = (aL²)^{−1} Σ_{k<d} |φ̂(τ−τ_k)|²: Parseval
gives per-k the factor 2π(φ⋆φ)(log n), |φ⋆φ| ≤ aL, zero for
log n > L; the k-sum is geometric with ratio e^{−2πi log n/L}:
|Σ_{k<d} n^{−iτ_k}| ≤ min(d, 1/|sin(π log n/L)|) ≤
min(d, L/(2 min(log n, L − log n))). Total: ≤ min(T, π/min(log n, L−log n)).
Applied to trace squares: Σ_{p^{2j} ≤ X} (log p/p^j)·weight ≈
(1/2)∫₀^L min(T, π/(L−v)) dv = O(log(TL)).

### 7.2 Square-class costs (M-currency)

A2: (bL/π)Σ_n Λ(n)²/(n log n) = (bL/π)(L + O(1)) [Mertens]. A3: pairs
(p^a, p^b), a+b even ≥ 4: Σ_p (log p)²/p²·O(L) = O(L) since
Σ_p (log p)²/p² = 0.7416. A4: r ≠ s prime powers ≤ √X with weights
(log r log s)/(rs)·min(T, 1/|log(r/s)|): per r the k = |r−s| sum gives
≈ 2 log r (1 + log T)/r; summed: ≈ 2L log T·(1/2)·... = O(L·log T);
with the (bL/π) prefactor: O(L² log T). Certificate: divide by a²L².

### 7.3 Dual negligibility for ν ≤ D^{1−δ} (Gevrey family weight)

In S1(ii) the k-th dual term carries F̃(kD/(2α²ν)). For Gevrey-2 F,
|F̃(y)| ≪ e^{−c√y}: at y ≥ e^{Δ}, e^{−c e^{Δ/2}} ≤ D^{−C} once
Δ ≥ 2 log log D + O_C(1). So all k ≠ 0 are ≤ D^{−C} (any C) whenever
D/(α²ν) ≥ (log D)^{2+o(1)} — covering ν ≤ D^{1−δ}, α ≤ D^{δ/4}. The
α > D^{δ/4} tail is the squarefree-detection remainder = task S4's
R_Y treatment. Note the endgame margin: at λ(D) = 1 − 1/log log D,
(1−λ)log D = log D/log log D ≫ log log D, so the TRACE dual stays
annihilated even at the endgame; only the sf-tail (§4.3) is at
breakeven there.

### 7.4 The B-block estimates behind the range table

Trivial (|c_ν| ≤ 1): fix m; near pairs |log(m/n)| ≤ 2/T carry weight T
against Λ-mass 4m/T (Chebyshev), far pairs 4m per dyadic shell,
log(TL) shells: B ≈ 4X log(TL). Crude-dual (|c_ν| ≲ √ν/D·polylog —
NOTE: provable per-ν only in the ranges where Poisson applies; for
♭-sums the honest pointwise bound is GS): B ≈ (X²/D)L·log(TL) ⇒
λ ≤ 1/2 + O(log log/log). GS pointwise (D^{−1/2}ν^{1/4}(log ν)^{1/2}):
B ≈ D^{−1/2}X^{3/2}L·polylog ⇒ λ ≤ 1/3 — below the 0.3467 gate, which
is why S4 must route through Sound's tail device instead. Needed at
λ*: |c_ν| ≪ ν^{−1/2+o(1)} on Λ⊗Λ-average, ν ≈ D^{1.101}.

### 7.5 Thresholds

H(λ) = 2 − 1/λ − λ/3 > 0 ⟺ λ² − 6λ + 3 < 0 ⟺ λ > 3 − √6 =
0.5505102…; Montgomery–Taylor m*(λ) = (cot θ + θ)/√2, θ = λ/√2:
root at 0.5501940 (computed by bisection). Distinct-zero certificate
(3 − m(λ))/2 > 0 ⟺ λ > (9 − √69)/2 = 0.3466881 (flat) /
0.3466589 (MT). Values: m(1/2) = 13/6, H(1/2) = −1/6,
(3 − m(1/2))/2 = 5/12.

### 7.6 Numerical corroboration (this study, 24 Aug 2026)

Over the 81,054 discriminants 8d, d ≤ 2·10⁵ odd squarefree:
avg χ_{8d}(9) = +0.74998 (κ = 0.75); avg χ_{8d}(25) = +0.83340
(κ = 5/6); avg χ_{8d}(225) = +0.62503 (κ = 5/8); non-squares
ν = 3, 15, 9973, 30021: |avg| ≤ 0.003, at the D^{−1/2}ν^{1/4} noise
scale. Prime constants: Σ_p (log p)²/p² = 0.7416,
Σ_p (log p)²/(p(p+1)) = 0.6285 (sieve to 2·10⁶ + integral tail).

---

## 8. References (verification status)

Primary sources read in full by this study's verification agents
(URLs as fetched, 24–25 Aug 2026):

- Soundararajan, Ann. of Math. 152 (2000) 447–488, arXiv math/9902163
  (PDF read). Family, Lemma 2.3, Lemma 2.6, Props 1.1–1.3, θ = 1/2
  mollifier, 7/8; Cor. 1.4 second moment X Q₃(log X) + O(X^{5/6+ε}).
  **VERIFIED.**
- Heath-Brown, Acta Arith. 72 (1995) 235–275
  (matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf, read). Thm 1
  (both variables odd positive squarefree), Cors 1–4, Thms 2–3.
  **VERIFIED.** ε-removability open; Liu, arXiv:2505.09637 (Acta
  Arith., accepted): constant exp₄(Cε^{−1}). **VERIFIED.**
- Granville–Soundararajan, GAFA 13 (2003) 992–1028, arXiv
  math/0206031 (read). Lemma 4.1: Σ*_{|d|≤x}(d/n) ≪
  x^{1/2}n^{1/4}(log n)^{1/2}, n ≠ □; p. 1014 square case with
  Π p/(p+1). **VERIFIED.** (Attribution correction vs "Jutila's
  bound".)
- Jutila, Analysis 1 (1981) 149–161: paywalled. First moment error
  O(D^{3/4+ε}), second moment (c/ζ(2))D log³D + O(D(log D)^{5/2+ε}):
  **SECONDARY** via Andrade–Keating arXiv:1208.1131 (1.6)–(1.7),
  Shen arXiv:1907.01107, Heath-Brown 1995 §1 (three consistent
  quotations). No Σ_d χ_d(n) lemma is evidenced in the 1981 paper:
  attribution **UNVERIFIED/retired**.
- Sono, J. Number Theory 206 (2020) 194–230 (no arXiv): smoothed
  second moment, square-root error. **SECONDARY** (DOI record + Shen).
- Conrey–Rodgers, arXiv:2208.01783 v2 (read; Math. Z. 311 (2025)).
  Thm 1 under Lindelöf for L(s,χ_d), d-aspect incl. imprimitive;
  N = D^η, 1 < η < 2; no unconditional η stated; 1-swap framing.
  **VERIFIED.**
- Soundararajan–Young, JEMS 12 (2010) 1097–1116, arXiv:0907.4747
  (read): GL(2) twisted second moment asymptotic under GRH
  (unconditional lower bound). **VERIFIED.**
- X. Li, Invent. Math. 237 (2024) 697–733, arXiv:2208.07343 (read):
  unconditional GL(2) twisted second moment; log-loss-free large sieve
  for Hecke coefficients via prime-square modulus inflation; no power
  saving (error X(log X)^{1/2+ε} smoothed). **VERIFIED** (venue via
  zbMATH: SECONDARY).
- Shen, Math. Z. 298 (2021) 713–745, arXiv:1907.01107 (read): fourth
  moment under GRH + unconditional lower bound. **VERIFIED.**
- Shen–Stucky, arXiv:2402.01497 (read): unconditional fourth moment
  of quadratic Dirichlet L-functions, error X(log X)^{6+ε}; "for the
  first time, an asymptotic formula for the fourth moment of a
  symplectic family". **VERIFIED.**
- Özlük–Snyder, Acta Arith. 91 (1999) 209–228 (CC-BY PDF read):
  symplectic density 1 − sin(2πα)/(2πα), support [−2,2] under GRH;
  15/16. **VERIFIED.** (BAMS Austral. 47 (1993): abstract only —
  support claim there UNVERIFIED.)
- Fiorilli–Parks–Södergren, Compositio 153 (2017) 1196–1216,
  arXiv:1601.06833 (read): Thm 1.3 unconditional one-level density,
  support (−1,1), power-saving error; (1,2) rows under GRH.
  **VERIFIED.**
- Bui–Florea, arXiv:1605.07092; CIS Crelle 681 (2013); CKLT
  arXiv:2607.00282; Hua–Yang arXiv:2608.16034: cited as adjudicated
  in `the-landing.md` (V-rows there); not re-fetched here.

Internal: `latex/family-theorem.tex` (v2.4-draft line numbers as
cited), `g2-weight-import.md` (17 Aug 2026, closed),
`experiment-height-axis/VERDICT-ZONE-D.md` (24 Aug 2026, J1
hostile-confirmed), `the-landing.md` (24 Aug 2026).

---

*End of study. SCOPING ONLY / CANDIDATE — nothing here is citable in
any article until independently hostile-verified; the §5.3 finding and
the §4.2 range table are the items most worth that verification first.*
