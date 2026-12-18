# G3 — the diagonal import matching: q-uniformity of the source's §7.3 transfer

**Date:** 17 August 2026.
**Object:** item (G3) of `latex/family-theorem.tex` Section 7 (lines 1870–1909,
post-16/8 corrected form). Per the corrected statement, what is open is the
uniformity as q → ∞ with T = (log q)^{2+ε₀} of exactly two objects, plus one
piece of bookkeeping:

- **(a)** the O_q(·) in the source's Lemma 5.1 for the coefficients Λ(n)χ(n);
- **(b)** the O(τ⁻²) in µ_χ, uniformly in q;
- **(c)** the article's l = log(qT/2π) versus the source's
  ℓ₁,χ = l + 2log2 − 1, and what the difference costs in the diagonal
  coefficient.

**Method (standing rule of PLAN observed):** every source claim below was
verified in the source itself — a fresh `pdftotext -layout` extraction of the
pinned v1 (`claude-2026-more-than-two-thirds.pdf`, SHA-256
`6792988e6cd0e17690621ce898abd5d534f98407741bc7cb14bbe7d07c77d72f`), byte-identical
to the reverse audit's `source-v1.txt`. Line references `src:` are to that
extraction; `tex:` to `latex/family-theorem.tex`. No secondary description was
relied on. Numerics: mpmath, 30 digits.

---

## Part A — the O_q(·) in Lemma 5.1 for Λ(n)χ(n): identically zero in the theorem's regime

**What the source says.** Lemma 5.1 (src:812–837) is stated "For x ≥ 2" with
**no q anywhere**: (5.1) are Chebyshev/Mertens-type bounds and (5.2) the two
asymptotics Σ_{n≤x}Λ(n)²/n = (log x)²/2 + O(log x) and
Σ(Λ(n)²/n)(log x − log n) = (log x)³/6 + O((log x)²), all proved by partial
summation from ψ(x) ∼ x and Mertens — absolute implied constants. §7.3
(src:1479–1480) then says: "|Λ(n)χ(n)| = Λ(n)1_{(n,q)=1}, so Lemma 5.1 holds
for these coefficients with O_q(·) errors (finitely many primes removed)."

**Where the q-dependence can live.** The transfer changes only the coefficient
support: the restricted sums differ from the unrestricted ones by the removed
terms n with (n,q) > 1 and Λ(n) ≠ 0, i.e. n = p^j with p | q.

1. **Upper bounds ((5.1), and Σa_n² ≪ L², (5.3)):** all terms are
   nonnegative, so the restricted sum is ≤ the unrestricted one. The absolute
   constants of Lemma 5.1 carry over verbatim; the "O_q" here is not a larger
   constant but a **smaller sum**. No q-dependence at all.
2. **Asymptotics ((5.2), which feed the diagonal D):** the removed mass for
   prime q is Σ_j (log q)² q^{-j} ≤ 2(log q)²/q, and for the L-weighted second
   formula ≤ 2L(log q)²/q. Uniform trivially.
3. **In the theorem's actual regime the removed set is empty.** Under the
   standing condition A5 (X < q/2, tex:269) with q prime, any n ≤ X with q | n
   and Λ(n) ≠ 0 would be n = q^j ≥ q > 2X — contradiction. So
   {n ≤ X : Λ(n) ≠ 0} ⊆ {(n,q) = 1} and the restricted and unrestricted sums
   **coincide exactly** on [1, X]: O_q ≡ 0. This is precisely the article's
   Appendix B.3 Step 0 (tex:2421–2434), and it is elementary enough to be
   machine-checked.

**Robustness beyond the article's scope.** For composite q (the Möbius layer),
the removed mass is Σ_{p|q} Σ_j (log p)²p^{-j} ≤ 2Σ_{p|q}(log p)² ≤ 2(log q)²,
still absolute and relatively O((log q)²/L³) = O(1/log q) against the main term
(log X)³/6 ≍ (λ log q)³. Uniformity survives even where the vacuity argument
does not.

**Conclusion (a): the O_q(·) is q-uniform in the polylog window — in fact it is
the zero function under A5 for prime q, and ≪ (log q)² absolutely without A5.**

## Part B — the O(τ⁻²) in µ_χ: the q cancels algebraically

**What the source says.** §7.3 (src:1471, 1483–1488):
µ_χ(τ) := (1/2π) log(q/π) + (1/2π) Re Γ′/Γ(1/4 + κ/2 + iτ/2), κ ∈ {0,1}, and
the claim µ_χ = (1/2π) log(q|τ|/2π) + O(τ⁻²), satisfying (2.8)–(2.10) with ℓ₁
replaced by ℓ₁,χ = log(qT/2π) + 2log2 − 1.

**The uniformity is structural, not asymptotic.** Since
log(q|τ|/2π) = log(q/π) + log(|τ|/2), the modulus q cancels **exactly** in the
remainder:

    µ_χ(τ) − (1/2π) log(q|τ|/2π) = (1/2π)[Re ψ(1/4 + κ/2 + iτ/2) − log(|τ|/2)],

a function of τ and the parity κ ∈ {0,1} **only**. There is no q left to be
uniform in. Whatever constant the O(τ⁻²) carries, it is the same constant for
every q.

**The constant, verified.** Numerically (mpmath, grid τ ∈ [1, 5000] plus
asymptotics, both parities):

    sup_{|τ|≥1, κ∈{0,1}} τ² · |µ_χ(τ) − (1/2π)log(q|τ|/2π)| = 0.02981…  (at τ = 1, κ = 0),

so the article's explicit form "≤ τ⁻² for |τ| ≥ 1" (B.3 Step 6, tex:2523–2524)
holds with a factor ≈ 33 to spare. The asymptote is clean: from
ψ(z) = log z − 1/(2z) − 1/(12z²) + …, with a := 1/4 + κ/2 the τ⁻²-coefficient
is (1/2π)(2a² − 2a + 1/3) = −1/24·(1/2π) = **−1/(48π) for both parities**
(2a² − 2a + 1/3 = −1/24 at a = 1/4 and at a = 3/4 alike; numerically
τ²·rem → −0.0066314… = −1/(48π) ✓). The article's claimed
ψ(1/4) = −γ − 3log2 − π/2 = −4.22745… also reproduces exactly.

**Downstream, uniformly in q.** The (2.10)-analogues follow with q-free error
constants: ∫_T^{2T} log(qτ/2π) dτ = T(l + 2log2 − 1) = Tℓ₁,χ exactly
(verified symbolically and numerically), so

    ∫_T^{2T} µ_χ = (T/2π)ℓ₁,χ + O(1/T),      ∫_T^{2T} µ_χ² = (T/4π²)ℓ₁,χ²(1 + O(ℓ₁,χ⁻²)),

the first because the remainder integrates to ≤ 0.03·(1/T − 1/2T), the second
because the cross term is ≪ l/T and the square of the remainder ≪ T⁻³, both
with absolute constants. This is exactly "(2.8)–(2.10) with ℓ₁ → ℓ₁,χ",
uniformly in q, at any T ≥ 1 — the polylog window imposes no extra condition
here beyond T → ∞.

**Conclusion (b): q-uniform, with the article's explicit constant confirmed
(33× margin) and the sharp asymptotic constant −1/(48π) recorded.**

## Part C — the l versus ℓ₁,χ bookkeeping: exact cost in the diagonal coefficient

The article's trace side already works with ℓ₁ = l + 2log2 − 1 (Lemma
`lem:trace`, tex:1120–1123). The unreconciled site is the second-moment
coefficient: `lem:diag` and the assembly use m(λ) = 1/λ + λ/3 with
**λ = L/l**, while the source's own machinery ((5.12)–(5.13), src:1189–1198,
transferred by §7.3) produces the coefficient at **λ₁ = L/ℓ₁,χ**:

    tr Ĝ_χ² = (TL/2π)(ℓ₁,χ² + L²/3)(1 + O(E_T)) = L²·m(λ₁)·N_χ(T,2T)·(1 + O(E_T)),

using N_χ(T,2T) = (T/2π)ℓ₁,χ + O(log qT). The exact cost of writing m(λ)
instead of m(λ₁):

    m(λ₁) − m(λ) = (2log2 − 1)·(1/L)·(1 − λλ₁/3)  > 0 for λ ≤ 1.

(Derivation: 1/λ₁ − 1/λ = (ℓ₁,χ − l)/L = (2log2−1)/L and
λ₁/3 − λ/3 = −(L/3)(2log2−1)/(lℓ₁,χ); verified numerically to machine
precision at log q ∈ {10², 10³, 10⁶}.) At the endgame λ = 1 − 1/loglog q this
is ≈ 0.3863·(2/3)/L ≈ **0.26/log q**, e.g. 3.5·10⁻³ at log q = 100 against an
endgame margin 1/loglog q ≈ 0.22 — two orders of magnitude below the stated
O(1/loglog q) error, and below every explicit error already carried
(l/T ≍ (log q)^{-1-ε₀} is smaller, (log q)^{-ε₀} is larger for ε₀ < 1; the
shift sits at (log q)^{-1}).

**Direction.** The true coefficient m(λ₁) is *larger* than the written m(λ),
so leaving the substitution unrecorded overstates H = 2 − m by ≈ 0.26/log q —
anti-conservative, though absorbed. The clean repair is the source's own
device: state the diagonal coefficient at λ₁ = L/ℓ₁,χ = λ(1 − (2log2−1)/ℓ₁,χ)
(exactly as the source's (5.13) does for ζ) and note H(λ₁(q)) = 2/3 −
O(1/loglog q) still, since H is C¹ near 1 with H′(1) = 2/3 and
|λ₁ − λ| = O(1/log q).

**Conclusion (c): reconciled — the cost is the explicit additive shift
((2log2−1)/L)(1 − λλ₁/3) ≤ 0.26/L in m(λ), absorbed by the endgame margin;
recommended fix is to restate the coefficient at λ₁.**

## Part D — exhaustiveness: why (a) and (b) are the only q-entry points

The §7.3 prime-side transfer (src:1479–1488) routes every q-dependence through
exactly two channels, and the source's §5 proofs confirm it line by line:

- The unimodular factors χ(n)n^{±i·} enter Propositions 5.3, 5.6, 5.7 and
  Lemma 5.2 **only through |a_n|** (src:1480–1483); Lemma 5.2
  (Montgomery–Vaughan) is q-free; the window moments (2.17)–(2.18) consumed by
  the error terms are functions of ϱ, w, L only. So the coefficient channel is
  entirely item (a).
- The archimedean channel is µ_χ, entirely item (b): q enters additively and
  exactly through log(q/π)/2π.
- The diagonal D itself (src:1089–1094, the "**D.**" paragraph of §5.4)
  contains no density factor and is χ-invariant via |χ(n)|² = 1 — verified: its
  evaluation uses only (5.9) (Fourier inversion, q-free), Σa_n² ≪ L²
  (item (a)) and ∫Φ²(|x| + T·1_{|x|>T})dx (window only).

**Robustness note (interface with G1/F6):** the D-error O(L² log L) consumes
∫Φ²|x|dx ≪ log L, a (2.18)-type envelope fact that for the Gevrey window
belongs to (G1)'s sphere. Even under the *broken* piecewise envelope of the
current B.6 (reverse audit F6), that integral is only ≪ L², making D's error
O(L⁴) = o(main TL³/6π) at rate L/T — so **G3's closure does not depend on the
F6 repair**; the envelope damage is confined to Lemma 5.4/E₂, i.e. to (G1).

---

## VERDICT: CLOSED

All three constituents of the corrected (G3) are settled affirmatively:

1. **(a)** The O_q(·) of Lemma 5.1 for Λ(n)χ(n) is q-uniform — identically
   zero under A5 (prime q, X < q/2), and ≪ (log q)² absolute without it.
2. **(b)** The O(τ⁻²) in µ_χ is q-uniform by exact algebraic cancellation of
   q; the remainder is a two-valued (κ = 0,1) q-free function with
   |rem| ≤ 0.0299·τ⁻² for |τ| ≥ 1 and asymptote −1/(48π)τ⁻²; the
   (2.10)-analogues follow with q-free constants at every T ≥ 1.
3. **(c)** The l vs ℓ₁,χ discrepancy costs exactly
   ((2log2−1)/L)(1 − λλ₁/3) ≈ 0.26/log q in m(λ) at the endgame,
   anti-conservative in sign but two orders below the O(1/loglog q) margin;
   restating the coefficient at λ₁ = L/ℓ₁,χ (the source's own (5.13) device)
   removes it entirely.

Scope of the closure: prime q, primitive χ ≠ χ₀, the regime of Theorem 1.1
(A5 in force); (b) and (c) hold without A5, (a) needs it only for the exact-zero
form.

**Self-assessed confidence: 0.85.**

**Three weakest steps, in order:**

1. **The exhaustiveness claim of Part D** — that the coefficient and
   archimedean channels are the *only* q-entries in the imported §5.4/§7.3
   material. I verified each proof of Prop 5.3/5.6/5.7 and Lemma 5.2 for
   q-entry, but a completeness claim over someone else's proofs is inherently
   weaker than a positive computation; a q-dependence hiding in an unexamined
   corner (e.g. a T₀(λ) threshold interacting with λ(q) → 1) would reopen the
   item at the level of explicit thresholds (q₀), not of the o(1).
2. **(b)'s explicit constant** rests on a numerical sup over a grid plus the
   Stirling asymptote, and on the repository Binet appendix for a formal proof;
   the q-uniformity itself is algebraic and safe, but "≤ τ⁻²" as a certified
   inequality still deserves the two-line Stirling-with-remainder writeup.
3. **(c)'s absorption argument** compares the 0.26/L shift against the
   O(1/loglog q) endgame margin using H's Lipschitz constant near λ = 1; if the
   endgame were ever re-tuned to chase a sharper rate (margin approaching
   O(1/log q)), the shift would have to be carried explicitly rather than
   absorbed.

## Proposed Section 7 wording (not applied; no tex touched)

Replace the (G3) paragraph (tex:1870–1909) by a closure record:

> *(G3) — resolved 17/8; see `g3-diagonal-import.md`.* The q-uniformity of the
> source's §7.3 transfer at T = (log q)^{2+ε₀} is now verified: the O_q(·) of
> its Lemma 5.1 for Λ(n)χ(n) is identically zero under A5 (Appendix B.3,
> Step 0) and ≪ (log q)² absolutely without it; the O(τ⁻²) in µ_χ is
> q-independent by exact cancellation — µ_χ(τ) − (1/2π)log(q|τ|/2π) depends
> only on τ and the parity κ, with |·| ≤ 0.03·τ⁻² for |τ| ≥ 1 (asymptote
> −1/(48π)τ⁻², both parities) — so the source's (2.8)–(2.10) hold with
> ℓ₁ → ℓ₁,χ uniformly in q. The l-versus-ℓ₁,χ bookkeeping is reconciled: the
> diagonal coefficient is exactly m(λ₁) with λ₁ = L/ℓ₁,χ, and
> m(λ₁) − m(λ) = ((2log2−1)/L)(1 − λλ₁/3) ≤ 0.26/L, absorbed by the
> O(1/loglog q) endgame margin; Lemma \ref{lem:diag} should state its
> coefficient at λ₁, mirroring the source's (5.13).

and remove (G3) from the "remain open" count in the abstract, status note and
Section 7 preamble (three sites: tex:200–215, 227, 237–242), which then carry
(G1) and any residue of (G2) only. Lemma \ref{lem:diag}'s *Import status*
paragraph keeps its content but drops "What survives as item (G3) …" in favour
of a pointer to the closure record.
