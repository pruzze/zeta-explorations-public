# G2 — the (5.10) weight-import audit: local derivation, correct constant

**Date:** 17 August 2026.
**Object:** item (G2) of `latex/family-theorem.tex` Section 7 (lines
1824–1868). Discharging it means deriving, in this article's normalisation
rather than transcribing, (i) the two inner integrals
∫_I (n/m)^{it} dt (opposite-sign, χχ̄) and ∫_I (mn)^{it} dt (same-sign, χχ),
(ii) the outer constant of the source's (5.10) and the normalisation of b, and
(iii) whether the weights min(T, 2/|log(m/n)|) and 2/log(mn) follow.

**Method:** all source claims verified in the pinned v1 itself (fresh
`pdftotext -layout` of `claude-2026-more-than-two-thirds.pdf`, SHA-256
`6792988e…c77d72f`, byte-identical to the audit's extraction). `src:` = source
extraction lines, `tex:` = `latex/family-theorem.tex`. The audit's F5 finding
(outer constant 1/(2π²), per-pair πbL, composite bL/π) was **re-derived from
scratch below, not assumed**; it comes out confirmed.

---

## 1. The article's normalisation is the source's

The article adopts the source's (5.6) verbatim per character (tex:1655–1657):
L² tr G̃_χ² = ∬_{ℝ²} K(τ,τ′)² ν_χ(τ)ν_χ(τ′) dτdτ′, whose main term after the
Lemma-5.4 end-effect step is M_χ = ∬_{I×I} Φ(τ−τ′)² ν_χ(τ)ν_χ(τ′), I = [T,2T].
Its prime density (tex:1086–1088) is

    P_{X,χ}(τ) = −(1/2π) Σ_{n≤X} a_n (χ(n) n^{−iτ} + χ̄(n) n^{iτ}),   a_n := Λ(n)/√n,

which at χ = 1 is the source's P_X (src:1069–1072). So one normalisation, and
the object whose off-diagonal weights (G2) audits is M[P_{X,χ}, P_{X,χ}] with
M[u₁,u₂] := ∬_{I×I} Φ(τ−τ′)² u₁(τ)u₂(τ′) (src:1030–1033). The window constants
(source (2.14)–(2.15), src:396–408):

    b := (1/L)∫φ⁴,   1 − 2w/L ≤ b ≤ a ≤ 1,   Φ := \widehat{φ²},   ∫_ℝ Φ² = 2πg(0) = 2πbL

(the last is Plancherel: ∫|\widehat{φ²}|² = 2π∫φ⁴ = 2πbL — derived, and it is
the *whole* of what "the outer 2πbL-structure" can legitimately mean). For the
article's Gevrey flat-top at w = 1: b = 1 + O(1/L), independent of q and χ.

## 2. Derivation of (5.10) in this normalisation

Expand the product; the four terms pair into conjugates
(term(χ,n)·term(χ̄,m) is the conjugate of term(χ̄,n)·term(χ,m)):

    P_χ(τ)P_χ(τ′) = (1/2π²) Re Σ_{n,m} a_n a_m [ χ̄(n)χ(m)·n^{iτ}m^{−iτ′}  +  χ̄(n)χ̄(m)·n^{iτ}m^{iτ′} ].

Substitute τ = τ′ + x. Then n^{iτ}m^{−iτ′} = n^{ix}(n/m)^{iτ′} and
n^{iτ}m^{iτ′} = n^{ix}(nm)^{iτ′}; for fixed x, τ′ ranges over
I ∩ (I − x) = [T + x⁻, 2T − x⁺] (x^± := max(±x,0)), empty for |x| ≥ T. Hence,
exactly (finite sums, Fubini on a compact box, Jacobian 1):

    M[P_χ,P_χ] = (1/2π²) Re Σ_{n,m} a_n a_m ∫_{−T}^{T} Φ(x)² n^{ix}
                  [ χ̄(n)χ(m) ∫_{T+x⁻}^{2T−x⁺} (n/m)^{iτ′} dτ′
                  + χ̄(n)χ̄(m) ∫_{T+x⁻}^{2T−x⁺} (nm)^{iτ′} dτ′ ] dx.

At χ = 1 this **is** the source's (5.10) (src:1077–1088), including its outer
constant: **1/(2π²)**, confirmed by derivation. Averaging over the q − 2
non-principal characters (finite sum, taken inside) replaces the character
factors by Lemma `lem:chars`'s real coefficients

    avg_χ χ̄(n)χ(m) = [φ(q)·1_{m≡n (q)} − 1]/(q−2),
    avg_χ χ̄(n)χ̄(m) = [φ(q)·1_{mn≡1 (q)} − 1]/(q−2),

(parity-resolved versions add the classes m ≡ −n and mn ≡ −1, coefficients
likewise ≤ 1 + O(1/q)); the χχ̄ block carries the ratio frequency (n/m)^{iτ′}
→ opposite-sign classes m ≡ ±n (q), the χχ block the product frequency
(nm)^{iτ′} → same-sign classes mn ≡ ±1 (q). This confirms the class/frequency
assignment of `lem:offdiag` (tex:1349 ff.), including the 15/8 correction that
the χχ product carries (mn)^{iτ}.

## 3. The two inner integrals

For real θ ≠ 0 and any a < b: |∫_a^b e^{iθτ′}dτ′| = |e^{iθb} − e^{iθa}|/|θ|
≤ 2/|θ|, and trivially ≤ b − a. Here b − a = T − |x| ≤ T. So, derived:

- **Opposite-sign** (θ = log(n/m), m ≠ n):
  |∫_{T+x⁻}^{2T−x⁺} (n/m)^{iτ′} dτ′| ≤ min(T, 2/|log(m/n)|).
- **Same-sign** (θ = log(nm) ≥ log 4 > 0, since Λ(1) = 0 forces n, m ≥ 2):
  |∫_{T+x⁻}^{2T−x⁺} (nm)^{iτ′} dτ′| ≤ min(T, 2/log(nm)) = 2/log(nm)
  whenever T ≥ 2/log(nm) — automatic on the mn ≡ ±1 classes, where mn ≥ q − 1
  gives 2/log(nm) ≤ 2/log(q−1) ≪ 1 ≤ T.

(Sanity-checked numerically on 200 random (a, b, θ): no violation.)

## 4. The outer constant, assembled

Taking moduli per pair (|Re z| ≤ |z|, |n^{ix}| = 1, class coefficient
≤ (q−1)/(q−2) = 1 + O(1/q)):

    |per-pair weight| ≤ (1/2π²) · ∫_ℝ Φ² · (inner bound) · (1 + O(1/q))
                     = (1/2π²) · 2πbL · min(T, 2/|log(m/n)|) · (1 + O(1/q))
                     = **(bL/π) · min(T, 2/|log(m/n)|)** · (1 + O(1/q)),

and identically (bL/π)·2/log(nm) for the same-sign classes. Cross-check via the
source's own O₁ route (src:1104–1131): its α_n^± := ∫ over half-range of
Φ(x)²n^{±ix} satisfy |α_n^±| ≤ ∫_0^∞Φ² = πbL (src:1114, and derived here since
Φ² is even), and its per-pair combination (1/2π²)·(1/|θ|)·(|α^+ + α^−| + |α^+ + α^−|)
≤ (1/2π²)(2/|θ|)(2πbL) = (bL/π)(2/|θ|) — the **same composite constant by both
routes**.

**Comparison with the article.** The article writes the weights as
2πbL·min(T, 2/|log(m/n)|) and 2πbL·2/log(mn) (tex:1352–1354, 1728–1736).
Since 2πbL = 2π²·(bL/π), the article's constant is exactly **2π² ≈ 19.74 times
the derived one** — the audit's F5 finding, now established independently. The
displays remain *true* as upper bounds (over-large constants are safe in that
direction), and b cancels from no ratio but is simply pinned in [1 − 2w/L, 1],
so every o(Tl) conclusion of `lem:offdiag` survives with 2π² to spare; but the
sharp constant in this article's normalisation is (bL/π), and the outer
constant of (5.10) is 1/(2π²) — the 2πbL is the value of ∫Φ², an *input* to
the weight, not the weight's constant.

## 5. Do the weights follow?

Yes. Sections 2–4 derive, locally and in the article's own normalisation,
exactly the two displays `lem:offdiag` consumes and step (R5) transcribes:

- opposite-sign pair (m, n), m ≠ n, m ≡ ±n (q):
  weight ≤ (bL/π)·min(T, 2/|log(m/n)|) ≤ 2πbL·min(T, 2/|log(m/n)|);
- same-sign pair, mn ≡ ±1 (q):
  weight ≤ (bL/π)·2/log(mn) ≤ 2πbL·2/log(mn);

with b := L⁻¹∫φ⁴ ∈ [1 − 2w/L, 1] defined and normalised here, q- and
χ-independent, and = 1 + O(1/L) for the article's window. The source node of
the chain source-(5.10) → (R5) → `lem:offdiag` is thereby no longer an
unaudited import: (5.10) itself has been re-derived (§2), its constant
identified (§4), and the extraction step (R5) performs is validated (§3).

---

## VERDICT: CLOSED

Both inner integrals and the outer constant are now derived rather than
transcribed; the weights min(T, 2/|log(m/n)|) and 2/log(mn) follow with
composite constant **(bL/π)(1 + O(1/q))** per pair; the article's 2πbL is a
valid upper bound carrying a factor-2π² slack, and its earlier description as
"the source's outer constant" was wrong exactly as recorded (first confirmed
finding, tex:1829–1839 — independently reconfirmed here). Nothing downstream
changes: `lem:offdiag`'s conclusion needs only an upper bound and a
q-independent b.

**Self-assessed confidence: 0.9.**

**Three weakest steps, in order:**

1. **The parity-resolved same-sign classes.** The mn ≡ −1 class enters only
   through parity blocks (even/odd character sums); I bounded all class
   coefficients by 1 + O(1/q) via Lemma `lem:chars` but did not re-derive the
   full parity bookkeeping (the −(q−2)⁻¹-weighted bilinear remainders of (R1),
   whose accounting lives in the repository draft's Lemma 4.5). Those
   remainders are outside G2's weight question but sit in the same display.
2. **Identification of normalisations.** The equality of the article's
   per-character second moment with the source's (5.6)/(5.10) object rests on
   the article's own declaration (tex:1655–1657) that it uses the source's
   identity verbatim; if the article's Ĝ-normalisation (the 1/aL² of
   tex:1076–1078) diverged from the source's G̃ anywhere in §5 of the source,
   a global factor would shift — though it would cancel from the error/main
   ratios where the weights are consumed.
3. **|Re z| ≤ |z| and the modulus-per-pair accounting** discards all
   oscillation in x (the n^{ix} factor) and between pairs; that is exactly
   what an upper-bound weight should do, but it means the derived (bL/π) is a
   bound, not an asymptotic — a referee asking for the *actual* size of a
   class's contribution is answered by `lem:offdiag`'s counting, not by §4.

## Proposed Section 7 wording (not applied; no tex touched)

Replace the (G2) paragraph (tex:1824–1868) by a closure record:

> *(G2) — resolved 17/8; see `g2-weight-import.md`.* The (5.10) import is now
> derived locally in this article's normalisation: expanding
> P_{X,χ}(τ)P_{X,χ}(τ′) and substituting τ = τ′ + x reproduces the source's
> (5.10) with outer constant 1/(2π²); the inner integrals obey
> |∫_{T+x⁻}^{2T−x⁺}(n/m)^{iτ′}dτ′| ≤ min(T, 2/|log(m/n)|) and
> |∫(nm)^{iτ′}dτ′| ≤ 2/log(mn); and with ∫Φ² = 2πbL, b := L⁻¹∫φ⁴ ∈
> [1 − 2w/L, 1], the per-pair weight is (bL/π)·min(T, 2/|log(m/n)|), resp.
> (bL/π)·2/log(mn), uniformly in q and χ. The 2πbL written in
> Lemma \ref{lem:offdiag} and step (R5) is 2π² times this — a valid upper
> bound (the audit's first confirmed finding, now rederived), retained there
> as a declared over-estimate. The acyclicity statement of (R5) now has an
> audited source node.

and either replace 2πbL by bL/π in the two displays of `lem:offdiag`
(tex:1352–1354) and (R5) (tex:1732), or keep 2πbL with the one-line note "an
over-estimate by 2π², see `g2-weight-import.md`". The notation paragraph
(tex:1323–1347) keeps its correction history but changes "is part of the
import specification … and is *not* verified here" to a pointer to the
derivation. Remove (G2) from the open count alongside the sites listed in
`g3-diagonal-import.md`; the open list then carries (G1) alone.
