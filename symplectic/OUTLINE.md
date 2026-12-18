# OUTLINE — "A positive proportion of simple critical zeros in the quadratic family at polylogarithmic height" (working title)

**Date: 24–25 Aug 2026.**

> **STATUS: SCOPING ONLY.** This outlines a paper that has NOT been
> started and, per NEXT-PAPER.md's standing start condition, does not
> start before Paper 1 is on arXiv with at least one human expert
> reading behind it. Everything here is CANDIDATE until hostile
> verification; the mathematical skeleton rests on SCOPE.md §4,
> which is single-pass scoping work.

This is the outline of SCOPE.md's recommended variant V1: family
𝔉(D) = {χ_{8ℓ} : ℓ odd squarefree, 8ℓ ∈ [D, 2D]} with smooth weight
Φ; window (T, 2T] at T = (log D)^{2+ε₀}; statistic
simple-and-on-line + distinct; engine smoothed Poisson/Jutila with
the dual estimate J(σ). Notation as in SCOPE.md §3. "tex n–m" means
line ranges of latex/family-theorem.tex at the 24 Aug 2026 working
tree (commit 347c230). Architecture mirrors Paper 1's section for
section, deliberately — the reviewer who has read Paper 1 should be
able to diff the two papers.

Throughout, per-section: **Imported** (from Paper 1, with tex
lines), **New**, **Hardest step**.

---

## §1. Setup and statement

Family, weight Φ, T, l, λ, L, X, Gabor lattice, window function
(Gevrey flat-top with integral-of-bump ramp, w = 1), the counted
quantities N, N₀^s, s₁, s₂, N_on, p(·), and the buffered window I′.
The theorem (see CANDIDATE THEOREM STATEMENT below), the dial
remark (constant = H(λ₀), λ₀ set by Hypothesis J), and the
admissibility table A1–A8 rebuilt for the discriminant aspect.

- **Imported:** tex 189–420 nearly wholesale — the window
  definitions, ramp-width convention (load-bearing paragraph tex
  238–262), Ĝ normalization, counting notation; the A-table
  discipline and the "conditional admissibility audit" frame
  (tex 330–420). A5's congruence-emptiness condition has no
  analogue; its slot is taken by the frequency-range bookkeeping
  X² = D^σ and the smooth-weight support condition.
- **New:** the family and its weight; conductor variation
  log(8ℓ) = log D + O(1) absorbed into l (one lemma-let); the
  dial/Hypothesis-J framing; the "what replaces the ALS" paragraph
  — REQUIRED in the introduction per NEXT-PAPER.md and
  the-landing.md §3 (the answer: a Poisson main term where
  orthogonality sat, generality traded for unconditionality, large
  sieve only on the error side — SCOPE.md §8.3).
- **Hardest step:** none technical; the writing discipline is the
  framing (symplectic analogue, never "first at polylog height";
  CIS/Sono/Paper 1 as occupied unitary neighbour).

## §2. Relation to prior work

Two tables mirroring Paper 1's Table 3 (tex 741–927): the unitary
neighbour column (CIS 2013, Sono 2021, Dickinson, Hua–Yang, Paper 1)
and the symplectic state of the art (Soundararajan 2000 87.5%
nonvanishing; Conrey–Soundararajan 2002 real-zero-freeness ~20%;
Özlük–Snyder 15/16 under GRH — 94.27% = (19 − cot(1/4))/16 with the
ILS-optimal test function at the same support; Baluyot–Pratt 9.64%
prime conductors, JEMS 24 (2022) 369–460; Fiorilli–Parks–Södergren
unconditional one-level density at support (−1,1); Shen–Stucky
unconditional fourth moment, arXiv:2402.01497; Conrey–Rodgers
Lindelöf-conditional ALS, length < 2; Bui–Florea 0.6725 in the
function-field ensemble). Corrections baked in from day one:
the-landing.md §1f's (CS is real-zero-freeness, NOT
low-lying-on-line; the ~94% belongs to Özlük–Snyder under GRH, not
Baluyot–Pratt) plus the research pass's citation traps (SCOPE.md
§12: Sound's Poisson lemma is 2.6; Baluyot–Pratt is JEMS, not
Crelle; no "CIS real-characters mean value" paper exists; Sono has
no quadratic-family moment paper; Heath-Brown's Thm 2 is the
FOURTH moment).

- **Imported:** the table discipline and the verify-against-source
  protocol; nothing verbatim.
- **New:** all content.
- **Hardest step:** none; risk is citation hygiene, covered by the
  standing rules and the recorded trap list.

## §3. The zero side (certificate layer)

Block structure, rank–trace inequality, Gevrey strip bound, tail
lemma, tail corollary.

- **Imported VERBATIM (q ↝ conductor 8ℓ):** lem:blocks (tex
  930–954; the involution ρ ↦ 1 − ρ̄ argument — for real characters
  the zero multiset is additionally conjugation-symmetric, which
  only strengthens the hypothesis), lem:ranktrace (tex 956–1113,
  including the c = 2 inequality and its independent-corroboration
  note), lem:gevrey (tex 1150–1189), lem:tail + cor:tail (tex
  1190–1414) — the tail is stated per character with the
  conductor-uniform local density N_χ(t+1) − N_χ(t) ≤
  A₀ log(q(t+3)), which holds for L(s, χ_d) with q ↝ 8ℓ by the
  standard argument; A₀'s value re-derived once.
- **New:** only the conductor-uniform density citation/derivation
  for real primitive characters (routine), and a remark that
  exceptional (Siegel) zeros need NO special treatment: they are
  real, hence at distance ≥ T from the window, and the tail
  machinery charges them like any far zero — the architecture
  nowhere uses a zero-free region. (Referee-anticipation remark;
  SCOPE.md §9 V1.)
- **Hardest step:** none; this section is the portability claim of
  RH-LANDSCAPE entry 1 made concrete.

## §4. The discriminant average (module M1 — the orthogonality replacement)

The engine lemma, stated once and consumed by §§5–8. Smoothed
average ⟨χ_{8ℓ}(v)⟩: Möbius split of μ²(ℓ) truncated at Y, Poisson
summation in ℓ modulo v — Soundararajan 2000 **Lemma 2.6**, an
EXACT identity [V]. The dual's verified three-tier structure
(SCOPE.md §8.1) is the section's spine: k = 0 nonzero iff v = □
(main term σ(v) = ∏_{p|v} p/(p+1)); generic k ≠ 0 killed by Φ̂
decay for v ≤ D^{1−ε} (the tier-0 corollary); **k = perfect square
exposed EXPLICITLY as a named secondary object J_□** — it is a
genuine secondary main term in the moment literature
(Soundararajan §5.3; the Fiorilli–Parks–Södergren support-1 phase
transition) and §7 must either bound it or charge it.

- **Imported:** nothing from Paper 1 (this replaces lem:chars, tex
  1589–1620). The mathematics imports from the literature at proof
  level, re-derived in the paper's own normalization (the
  (G2)-style weight-import discipline of tex 1721–1755 applies:
  derive, don't read off). Soundararajan's remark that the k = □
  terms do not arise for non-quadratic twists is the introduction's
  symplectic/unitary contrast, quotable.
- **New:** the exact statement shape needed here (explicit dual,
  smooth weight, uniformity in v ≤ D^σ), the tier-0 corollary, and
  the J_□ interface.
- **Hardest step:** none mathematically (standard); the care point
  is stating the dual REMAINDER and J_□ so that §7 consumes them
  without re-derivation — this lemma's interface is the paper's
  load-bearing joint.

## §5. The averaged trace

⟨tr Ĝ⟩ = ⟨N⟩(1 + O(𝒯_D)).

- **Imported:** Steps 1–2 verbatim (tex 1438–1501: explicit formula
  per lattice state — the Π_X pole density absent since L(s, χ_d) is
  entire; archimedean part per character with the single parity
  κ = 0, so the parity bookkeeping of tex 1417ff simplifies).
- **New:** Step 3 (replacing tex 1502–1546): (a) square class
  n = p^{2k} with per-frequency kernel weight ≪ min(T, 2/log n) —
  contributes O(log log X); the weight extraction is a mini-lemma
  mirroring the (R5) computation (tex 2198–2226) on single
  frequencies, including the near-X resonance handled by the
  autocorrelation zero of φ⋆φ (SCOPE.md §4.2 [C]). Corroboration
  from the density literature [V]: the n = p² diagonal is literally
  the −½φ(0) symplectic term of the one-level density
  (Fiorilli–Parks–Södergren Lemma 2.1); here the 1/log n kernel
  weight at height T suppresses it — the paper's "where the
  symmetry type went" remark in miniature. (b) Non-square
  frequencies: tier-0 orthogonality (all n ≤ X ≤ D^{λ₀(1+o(1))},
  sub-conductor for λ₀ < 1) — error O_A(D^{−A}); consistent with
  the literature's unconditional support-(−1,1) density (FPS
  Thm 1.3), the same character-sum fact in density language.
- **Hardest step:** the square-class weight mini-lemma — routine-
  shaped but new; it is also the first thing to hostile-verify
  since the trace normalization feeds everything.

## §6. The averaged second moment I: diagonal and square classes

The analogue of lem:diag + Lemma 4.4 (lem:offdiag). Class anatomy
of mn = □ on prime-power support [SCOPE.md §4.1, §4.3 — C]:

- **Class A (true diagonal m = n):** coefficient σ(n²) =
  ∏_{p|n} p/(p+1); deviation from Paper 1's exact 1 is O(1)
  absolute, O(1/l²) relative — m(λ) and hence H(λ) unchanged.
  Imports the source-§5.4 diagonal evaluation exactly as lem:diag
  does (tex 1622–1718), including the λ₁-vs-λ reconciliation
  device.
- **Class B (same prime, unequal: (p^a, p^b), a ≡ b mod 2):**
  weight 2/|log(m/n)| = O(1/log p); total O(1). Elementary.
- **Class C (distinct-prime squares (p^{2a}, r^{2b})):** the
  genuinely new class — near-diagonal pairs of prime squares with
  the min(T, 2/|log(m/n)|) weight. Dyadic-in-gap counting with
  Brun–Titchmarsh (the one new classical import, playing the role
  Paper 1's q-spacing played) gives O(l·log T), relative
  O(log T/T) [C]. This is where the symplectic structure actually
  bites, and where the paper's "where the symmetry type went"
  remark (SCOPE.md §7) lives.
- **Class D (same-sign branch, mn = □, including its diagonal
  m = n):** weight 2/log(mn); the m = n subclass costs O(L)
  (mirror of Paper 1's case (iv)(a) same-sign diagonal, tex
  1774–1776, 1928–1958 — here EVERY m = n is in the class, since
  n² is always a square, but the 1/log(n²) weight caps the total);
  off-diagonal square pairs O(L) [C]. Relative O(λ/T).
- **Statement discipline:** mirror Lemma 4.4's statement shape
  (weights stated as hypotheses certified later, scope-of-
  uniformity paragraph, explicit rate display). Expected binding
  rate of this section: O(log T/T) from Class C — note this is
  FASTER than Paper 1's binding 16π(log q)^{−ε₀}; the port's rate
  will instead be set by §7.
- **Imported:** lem:diag proof shape (tex 1622–1718); the b-constant
  paragraph (tex 1719–1755) verbatim; case-anatomy discipline of
  lem:offdiag (tex 1757–1992) as a template.
- **New:** all four class estimates (A-deviation, B, C, D).
- **Hardest step:** Class C's uniform constant (Brun–Titchmarsh in
  short multiplicative windows, all dyadic ranges up to √X) — and
  keeping its statement honest at every T ≥ 1 vs only-in-window,
  mirroring the scope-of-uniformity paragraph of tex 1786–1812.

## §7. The averaged second moment II: the dual estimate (module M2 — the crux)

Hypothesis J(σ) (SCOPE.md §4.5, as restated below: after J_□
extraction) proved for the largest reachable σ: control of
Σ c_m c_n w(m,n) E(mn; D) over non-square pairs, X² = D^σ.
Architecture per SCOPE.md §8.3 [C]:

1. tier-0 disposal of pairs with mn ≤ D^{1−ε};
2. Poisson dual inserted from §4's explicit remainder; Möbius/Gauss
   sum bookkeeping; quadratic reciprocity to flip (d|v) data into
   character data in the dual variable k;
3. **extraction of the k = □ secondary term J_□** (new step, forced
   by the verified dual structure): compute it under the Λ-supported
   kernel-weighted coefficients; if o(Tl), done; if main-term-sized,
   charge it to the certificate budget with its sign (H(λ₀) then
   acquires a computable correction — the go/no-go night prices
   this before commitment);
4. the τ-integral factorization of the opposite-sign weight
   (min(T, 2/|log(m/n)|) = |∫_T^{2T}(m/n)^{iτ}dτ|-shape) turning
   the pair sum per dual frequency into a positive quadratic form;
5. Heath-Brown's quadratic large sieve on the dual side —
   unconditional, inequality form, (MN)^ε losses affordable there;
   use the squarefree-supported Corollary 1 (the clean ‖a‖² form)
   on the prime part and split prime powers off trivially (the
   general Corollary 2 carries the square-detecting bilinear RHS —
   the trap SCOPE.md §8.3 records);
6. the same-sign branch (weight 2/log mn ≪ 1/log D on the live
   range) — expected easier, checked separately.

- **Imported:** nothing — this section is the paper's original
  contribution and the referee's main target. The introduction's
  ALS paragraph (§1) points here.
- **New:** everything. Named frontier to beat: Cauchy–Schwarz in
  v = mn plus Jutila's mean-value bound (Analysis 1 (1981), eq.
  (3.4)) leaves a deficit D^{(σ−1)/2+o(1)} — D^{0.05} at the
  minimum viable dial [C]. Candidate imports for the missing
  cancellation: Shen–Stucky's diagonal/off-diagonal
  cross-cancellation (unconditional fourth moment,
  arXiv:2402.01497); MDS are a settled dead end for this purpose
  (SCOPE.md §8.5).
- **Hardest step:** closing that small-power deficit at the dial
  value chosen (the go/no-go night of SCOPE.md §11 exists to price
  exactly this). FAILURE MODE declared in advance: if no σ > 1.1010
  is reachable, there is no theorem on this route (SCOPE.md §10) —
  the paper is not written around a weaker statement.

## §8. The reduction through the source's §5 (the (R)-steps re-run)

Mirror of tex 2115–2263, re-run for the quadratic family:

- (R1) becomes the POISSON split: main σ(v)1_{v=□} density product
  plus explicit dual remainder (no −1/(q−2) bilinear leftovers;
  instead the dual remainder is carried to §7). Imported shape,
  new content.
- (R2) end effects: the averaged-kernel Cauchy–Schwarz device
  imports (tex 2156–2196), BUT the majorant ⟨ν²⟩ ≪ l² is NOT free
  here (SCOPE.md §8.4 [C] — the finding of this pass). Three
  candidate routes, to be settled in M2's campaign: (i) integrated
  (not pointwise) end-zone bound exploiting oscillation; (ii) a
  restructured Lemma-5.4 import charging end effects to the
  already-computed second moment on a widened window (must dodge
  the cycle tex 2227–2251 documents — the acyclicity audit REDOES
  itself here and must be redone explicitly); (iii) J(σ)'s
  pointwise companion (stated in Hypothesis J). The Lemma-F
  analogue (tex 3070–3811) is rebuilt around whichever route
  survives.
- (R3) archimedean square: imports verbatim, single parity.
- (R4) diagonal: §6 Class A.
- (R5) weight extraction: imports verbatim (tex 2198–2226) — the
  weights are window-side objects, family-blind; re-derive the
  outer constant in this paper's normalization per the (G2)
  discipline.
- (R6) parity resolution: DELETED — the 𝔉(D) family is all-even
  (the one free simplification of the port; noted in §1).
- **Hardest step:** (R2) — this is the second research risk after
  §7 and the two share machinery; budget them together.

## §9. Assembly and the endgame

⟨s₁⟩/⟨N⟩ ≥ 4 − 2 − m(λ₀) − o(1) = H(λ₀) − o(1); distinct
⟨N_d⟩/⟨N⟩ ≥ (3 − m(λ₀))/2 − o(1).

- **Imported:** tex 1993–2114 nearly verbatim: the
  Â ↝ Ĝ passage with the tail charge, the buffer return D₀l = o(Tl),
  the counting inequality averaging, Table-4-style uniformity audit.
- **New:** λ₀ is FIXED (no λ(q) → 1 endgame, no 1/log log loss —
  the o(1) budget is the engine's rate plus l/T); the A8-analogue
  budget line collects: trace error, Class C rate O(log T/T), §7's
  engine rate (the binding term, symbolic until M2 lands), tail
  θ₀ ≤ (log D)^{−K}. The MT-profile variant runs in parallel
  exactly as in tex 2029–2040 (only m ↝ m* changes).
- **Hardest step:** none new; bookkeeping.

## §10. Declared gaps and their closure; methodology

Mirror tex 2264–2722: the declared-gaps ledger opens with (G1′) =
the J(σ)-vs-(R2) interface audit, (G2′) = the M1 dual-remainder
normalization audit, (G3′) = D-uniformity of the source-§5.4
diagonal import in the discriminant aspect (the (G3) question
re-asked with q ↝ D — its Paper-1 closure does NOT transfer
automatically and must be re-audited). AI-assisted-methodology
section carried over with this project's standing text.

## Appendices

- **A. Gevrey constants:** verbatim import (tex 3003–3069).
- **B. Decoupling / Lemma-F analogue:** rebuilt per §8(R2) — the
  one appendix that does NOT port (SCOPE.md §8.4).
- **C. The Montgomery–Taylor variant:** imports tex 3975–4578 with
  m* in place of m; constants H*(λ₀), dist*(λ₀) from the dial table.
- **D. (optional) The function-field pilot:** if the §11 go/no-go
  night's FF computation is clean, it is worth an appendix — the
  free/positive gap exhibited exactly in the hyperelliptic ensemble,
  as both motivation and consistency check (and the bridge to the
  separate Bui–Florea-raise note, which stays OUT of this paper).

---

## CANDIDATE THEOREM STATEMENT

All labels [C]. Constants: H(λ) = 2 − 1/λ − λ/3;
m(λ) = 1/λ + λ/3; dial table in SCOPE.md §4.5.

> **Hypothesis J(σ)** (σ > 1). Let Φ ∈ C_c^∞([1,2]), Φ ≥ 0, and let
> E(v; D) := ⟨χ_{8ℓ}(v)⟩_Φ − σ(v)·1_{v=□} be the discriminant-
> average remainder of §4 (M1), and J_□ its square-index dual part
> (the k = □ terms of Lemma 2.6, isolated in §4). With
> c_n = Λ(n)/√n, X² = D^σ, T = (log D)^{2+ε₀}, and the §8(R5)
> weights w(m,n) ≤ 2πbL[min(T, 2/|log(m/n)|) + 2/log(mn)]:
>
>   Σ_{m,n ≤ X, mn ≠ □} c_m c_n w(m,n) [E(mn; D) − J_□(mn; D)]
>     = o(T·l),
>
> the J_□ total is computed and equals c_□·Tl·(1+o(1)) for an
> explicit constant c_□ ≥ 0 (conjecturally o(Tl), i.e. c_□ = 0 —
> to be settled by the go/no-go computation, SCOPE.md §11.3),
> and the pointwise companion
> ⟨(Σ_{n ≤ X} c_n χ_{8ℓ}(n) cos(τ log n))²⟩ ≪ l² uniformly in τ.
> The theorem's constant is then H(λ₀) − c_□ (flat profile).

> **THEOREM (candidate — the symplectic family theorem).** Fix
> ε₀ > 0 and λ₀ ∈ (3 − √6, 1) such that Hypothesis J(2λ₀) holds,
> and let Φ be as above. For ℓ odd and squarefree let χ_{8ℓ} be the
> even primitive quadratic character of conductor 8ℓ, and for
> T = (log D)^{2+ε₀} let N_{χ_{8ℓ}}(T, 2T] and
> N^s_{0,χ_{8ℓ}}(T, 2T] count its nontrivial zeros in the window
> (with multiplicity; simple and on the critical line). Then, as
> D → ∞,
>
>   Σ_ℓ Φ(8ℓ/D) N^s_{0,χ_{8ℓ}}(T, 2T]
>     ≥ (H(λ₀) − o(1)) · Σ_ℓ Φ(8ℓ/D) N_{χ_{8ℓ}}(T, 2T],
>
> and the analogous bound with (3 − m(λ₀))/2 holds for distinct
> zeros. Under the Montgomery–Taylor profile of Appendix C the
> constants improve to 2 − m*(λ₀) and (3 − m*(λ₀))/2.

**What determines the constant — stated honestly.** Everything is
pinned except λ₀ and c_□. λ₀ is pinned by exactly one thing: the
largest σ = 2λ₀ for which module M2 proves Hypothesis J(σ); c_□ by
the square-index dual computation (expected 0, not yet computed —
if positive it subtracts directly from the constant). The free tier
(smooth Poisson below the conductor) gives σ = 1 − ε, which yields
H < 0 — no theorem. The minimum viable σ is 2(3 − √6) = 1.1010…;
every increment of σ beyond it converts directly into the constant:
σ = 6/5 → 2/15, σ = 4/3 → 5/18, σ = 3/2 → 5/12, σ → 2 → 2/3. The
last is believed out of current reach — it would outstrip the
Lindelöf-conditional Conrey–Rodgers frontier (length < 2), though
Shen–Stucky's unconditional fourth moment shows technology of
comparable depth exists, so it is the programme's ceiling rather
than a proven wall (SCOPE.md §4.5). If the number must be guessed
today: the honest target band is H ∈ [2/15, 5/12], and "a positive
proportion, first in the family, with an explicit constant on a
declared dial" is the paper — not "two thirds".
