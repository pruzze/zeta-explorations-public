# Two thirds of the low-lying zeros of Dirichlet L-functions, on average: a draft

**Version 0.5, 2026-08-13.** This is a *draft with declared gaps*, assembled
by Claude (Anthropic) in a session guided by Fredrik Prüzelius, toward the
statement flagged as open in Remark 7.2(iii) of the paper
*"More than two thirds of the zeros of the Riemann zeta function lie on the
critical line"* (2026-08-10; "the paper"). Results marked **[GAP-·]** are
not proved here; §7 lists them. Nothing in this document has been refereed.
Numerical support: `NOTE.md`, `gevrey-family.md`, and the scripts in this
repository.

## 1. Setup and statement

Let q be prime, q → ∞. All q−2 non-principal characters χ mod q are
primitive; κ = κ(χ) ∈ {0.1} denotes parity. Fix ε₀ > 0 and put

    T := (log q)^{2+ε₀},    l := log(qT/2π),    ℓ₁ := l + 2 log 2 − 1,
    λ = λ(q) := 1 − 1/loglog q,    L := λl,    X := e^L = (qT/2π)^λ.

Window I := (T, 2T]; margins D₀ := (λ/(4c_ϱ))²(1+ε₀/4)² l² (the
ε₀-slack is essential: without it the tail exactly cancels X^{1/2}
and does not decay — see Cor. 2.5); I′ :=
(T−D₀, 2T+D₀]. Gabor lattice τ_k := T + kh, h := 2π/L, 0 ≤ k < d :=
⌊LT/2π⌋. The window φ is the Gevrey flat-top φ(u) = ϱ_B((L/2−|u|)/w),
w = 1, with the *integral-of-bump* ramp

    ϱ_B(x) := I_b^{−1} ∫₀^x h(t)h(1−t) dt,   h(t) := e^{−1/t}·1_{t>0},
    I_b := ∫₀¹ h(t)h(1−t)dt = 7.0299·10⁻³,

chosen (rather than the smoothstep f/(f+f(1−·))) because its derivative
is a pure product of two copies of h, which makes the Gevrey constants
of Appendix A provable by Cauchy's formula and Leibniz alone — no
quotient algebra. Measured transform decay for this ramp:
e^{2.85 − 1.444√β} (R² = 0.995). Constants a := (1/L)∫φ²,
b := (1/L)∫φ⁴, g := φ²⋆φ² as in the paper.

For each χ let W_χ(f,g) := Σ_ρ m_ρ h_f(γ_ρ) conj(h_g(γ̄_ρ)) over the
nontrivial zeros of L(s,χ), G_χ the d×d matrix W_χ(f_k, f_l) for
f_k = φ(u)e^{−iτ_k u}, and Ĝ_χ := G_χ/(aL²). N_χ(I), N*₀,χ(I), s₁(χ)
count zeros in I as in the paper (with multiplicity; distinct-on-line;
simple-on-line).

**Theorem* (family-averaged Theorem E).** *With the above choices, as
q → ∞,*

    (1/(q−2)) Σ_{χ≠χ₀} N^s₀,χ(T, 2T)  ≥  (2/3 − O(1/loglog q)) · (1/(q−2)) Σ_{χ≠χ₀} N_χ(T, 2T),

*for SIMPLE on-line zeros N^s₀,χ; distinct on-line zeros N*₀,χ satisfy
the analogous bound with 5/6. (Consistency fix 15/8: the display
previously carried N*₀,χ at 2/3 AND 5/6 at the same time — the tex had the right
convention all along: simple 2/3, distinct 5/6.)*

The asterisk records that the former constant-level gaps
**[GAP-A]–[GAP-C]** are closed (§7); what remains is the meta-gap:
unrefereed, and §2–§5 not yet formalized in Lean. Note each χ's negative
ordinates are the positive ordinates of χ̄, so the family average over
the one-sided window is the natural two-sided count.

**Context (comparison class — NOT directly comparable percentages;
reframed 14/8 after external critical reading).** The natural
comparison is the unconditional Levinson-type class: 56 %
(Conrey–Iwaniec–Soundararajan 2013, asymptotic large sieve,
mollifier length q^{1−ε}; 58.65 % optimal mollifier) and 60.44 %
(Sono, arXiv:2105.07422, Feng's mollifier, window
(log Q)² ≤ T ≤ (log Q)^A — the same T-class as ours, even primitive
characters). IMPORTANT: these percentages are NOT directly comparable
with ours — they average over W-weighted CONDUCTORS (Sono over
even primitive characters), whereas Theorem* fixes ONE large prime
q and averages over the non-principal characters mod q. The
exact relation between the family formulations has not been established,
and every "we improve the record" formulation is to be avoided until
it has. Within the fixed-modulus family the proportion is 2/3 — the family
analogue of the source paper's 67.25 % > 41 % for ζ — and the draft is
unrefereed, with declared gaps.

**The bridge corollary (14/8).** Since the theorem is per modulus with an
EXPLICIT q-free constant in the O(1/loglog q) error (the uniformity table
in the assembly section), it aggregates trivially over non-negative
weights: for W ≥ 0 supported in [1.2], the W-averaged
inequality holds over PRIME CONDUCTORS q ≍ Q with error O(1/loglog Q); also
unweighted over q ≤ Q (counted correctly 15/8: ≍ q(log q)^{3+ε₀} zeros
per modulus, so moduli ≤ √Q contribute ≪ Q^{1+o(1)} against a total of
≫ Q^{2−o(1)} — relatively O(1/Q); the √Q split does double duty and
absorbs the q₀ threshold; loglog√Q = loglog Q − log 2, so the rate stands). This is the honest point of contact with
the CIS/Sono normalization: the same TYPE of average, but the subfamily of
prime conductors — their 56–60.44 % says nothing about that particular one (a
whole-family average controls no subfamily), and our 2/3
says nothing about the whole family (composite moduli require a family trace
+ a second moment with imprimitive characters — open). Within the
subfamily the corollary is, as far as we know, the first of its kind
IN THE POLYLOG WINDOW — rescaled 15/8 after the literature search
(literature-fixed-modulus.md): fixed-modulus results DO EXIST (Dickinson
2024: 38.2 % simple+on-line at ONE modulus; Wu 2019: 40.74 % per
individual χ; Bauer 2000) but they all require T ≫ q^ε or more, whereas
our window is polylog — the hypothesis classes are mutually
exclusive. The correct claim: "first in the CELL (fixed modulus + polylog
window)", not "first at a fixed modulus" and not "a record among the
neighbours". The only earlier attempt in the cell (Ji) has been withdrawn.

## 2. Zero side

### 2.1 Block structure and rank–trace (complete; ports verbatim)

**Lemma 2.1.** *For each χ, the multiset of zeros of L(s,χ) is invariant
under ρ ↦ 1−ρ̄ (functional equation composed with conjugation,
L(s̄,χ)‾ = L(s,χ̄) and χ ↔ χ̄), so G_χ is real symmetric, and the paper's
Prop. 4.1 holds per character: Â_χ = P_χ + Q_χ with P_χ ⪰ 0,
rank P_χ ≤ s₁(χ) + s₂(χ), tr P_χ ≤ N_on,χ(I′), n₊(Q_χ) ≤ p(χ).*

**Lemma 2.2** (rank–trace; the paper's Lemma 3.2, Lean-verified there)
*applies per character and is linear in tr and ‖·‖²_F; hence the
counting inequality of the paper's Prop. 4.4(ii),*

    s₁(χ) ≥ 4 tr Â_χ − 2N_χ(I′) − ‖Â_χ‖²_F,

*averages over the family termwise.*

### 2.2 Gevrey strip bound

**Lemma 2.3.** *For the window of §1 and 0 < |r|, |y| ≤ 1/2,*

    |φ̂(r − iy)| ≤ e^{L|y|/2} · C_ϱ · (1 + w|r|) · |r|^{−1} · e^{−(2/3)√(w|r|)},

*with the explicit constant C_ϱ = 2e^{9/2}/I_b ≤ 2.6·10⁴. Proof:
Appendix A (Cauchy bound on e^{−1/t}, Leibniz for the product bump,
k-fold integration by parts optimized at k ≈ √(β/9)). The measured decay
c = 1.444 is sharper than the proved 2/3; only some c > 0 is needed for
the theorem's shape, the constant affecting only D₀ and ε₀.*
**(GAP-A of earlier versions: closed.)**

### 2.3 The tail (the paper's Prop. 4.2, Gevrey version)

**Lemma 2.4.** *Let A₀ be such that N_χ(t+1) − N_χ(t) ≤ A₀ log(q(t+3))
for all t ≥ 0 and all χ mod q (classical, conductor-uniform). Then*

    ‖Ê_χ‖ ≤ θ₀ ≪ C_ϱ² X^{1/2} L log(qT) · e^{−2c_ϱ√(w D₀)}.

*Moreover the trace norm obeys the same bound: ‖Ê_χ‖₁ ≤ Σ_{γ∉I′} m_ρ‖u_ρ‖²
(each far zero contributes the rank-one uu^T with ‖uu^T‖₁ = ‖u‖²), which
is the very sum estimated below — as in the paper's Prop. 4.2.
Full proof: the article (`latex/family-theorem.tex`), Lemma "tail",
v0.9+ — shell decomposition against the conductor-uniform density,
strip factor entering at the squaring step.*

*Proof sketch.* As in the paper: for a far zero,
‖u_ρ‖² ≤ X^{1/2}C_ϱ²(L/2π)∫_D^∞ r^{−2}e^{−2c_ϱ√(wr)}dr with
D = dist(γ, I) ≥ D₀ (Lemma 2.3 with |y| < 1/2 gives the X^{1/2} after
squaring); sum over distance shells against A₀ log(q(t+3)) (Appendix
B.4); the shell sum converges by the stretched exponential. ∎(sketch)

**Corollary 2.5.** *With D₀ = (λ/(4c_ϱ))²(1+ε₀/4)² l²: rigorously
(c_ϱ = 2/3) D₀ = (3λ/8)² l² ≈ 0.14 l²; with the measured c = 1.444,
D₀ ≈ l²/33. Either way θ₀ ≤ (log q)^{−K} for every fixed K, and
D₀·l = o(T l) = o(avg N) precisely because T = (log q)^{2+ε₀}. The
paper's Prop. 4.5 and the error structure of its (4.6) then hold per
character with these θ₀, D₀.*

This corollary is the reason T must be a power of log q: the strip
factor X^{1/2} = (qT/2π)^{λ/2} in Lemma 2.4 must be beaten by
e^{2c_ϱ√(wD₀)}, forcing D₀ ≍ l², and (4.6)'s O(D₀ l) error then forces
T ≫ l².

## 3. Averaged trace

**Lemma 3.1.** *(1/(q−2)) Σ_χ tr Ĝ_χ = avgN·(1 + O(𝓔₁)) where
avgN := (1/(q−2))Σ_χ N_χ(T,2T) = (T/2π)ℓ₁(1 + O(l/T)) and*

    𝓔₁ ≪ (√X/q + q^{−1/2}) l² / (Tℓ₁/2π·)‑scale + q^{−1} + (paper's per-χ archimedean errors).

*Proof sketch.* tr Ĝ_χ = ∫(Σ_k φ̂(τ−τ_k)²)ν_{X,χ}(τ)dτ with
ν_{X,χ} = μ_κ + P_{X,χ} (no pole term). The archimedean part is the
paper's Prop. 5.3 per parity, whose conductor-uniform inputs are proved
in Appendix B. The prime part averages by

    (1/(q−2)) Σ_{χ≠χ₀} χ(n) = [φ(q)1_{n≡1 (q)} − 1]/(q−2),  (n,q) = 1:

the n ≡ 1 class has n ≥ q+1, so Σ_{n≡1,n≤X}Λ(n)/√n ≤
log X·(2√X/q + q^{−1/2}) by trivial AP-counting and partial summation;
the −1/(q−2) term is (q−2)^{−1} times a ζ-type sum ≪ √X·-free bounded
by the paper's own trace error, i.e. relative O(1/q)·-scale. ∎(sketch;
full proof in the article, Lemma "averaged trace", v0.9+ — explicit
formula per state, archimedean per parity with Appendix B's analytic
constants, AP-counting with Lean citations.)*

## 4. Averaged second moment

Throughout a_n := Λ(n)/√n (n ≤ X, (n,q) = 1), y_n := log n.

**Lemma 4.1 (reduction; averaged end effects).** *With K(τ,τ') :=
Σ_{0≤k<d} φ̂(τ−τ_k)φ̂(τ'−τ_k),*

    L² avg_χ tr G̃_χ² = ∬_{I×I} Φ(τ−τ')² avg_χ[ν_χ(τ)ν_χ(τ')] dτdτ' + O(L³ l² · log-factors),

*where the end-effect estimate (the paper's Lemma 5.4) is applied to the
averaged bilinear kernel avg_χ[ν_χ(τ)ν_χ(τ')], which is ≪ l² pointwise
by orthogonality (diagonal Σ_{n≤X}Λ(n)²/n ≪ l² plus congruence terms),
in place of the fatal per-character pointwise bound |ν_χ| ≪ √X. The
interchanges are justified in Appendix C.1.*

**Lemma 4.2 (character sums).** *For q prime, (mn, q) = 1:*

    (1/(q−2))Σ_{χ≠χ₀} χ(m)χ̄(n) = [φ(q)1_{m≡n} − 1]/(q−2),
    (1/(q−2))Σ_{χ≠χ₀} χ(m)χ(n)  = [φ(q)1_{mn≡1} − 1]/(q−2),

*and parity-resolved (needed for the μ×P cross terms):*

    (2/φ(q)) Σ_{χ(−1)=+1} χ(n) = 1_{n≡1} + 1_{n≡−1} + O(1/q),
    (2/φ(q)) Σ_{χ(−1)=−1} χ(n) = 1_{n≡1} − 1_{n≡−1} + O(1/q).

*Proof:* orthogonality of the full character group; split by
(1 ± χ(−1))/2; remove χ₀. ∎

**Lemma 4.3 (diagonal).** *The m = n terms give*

    (φ(q)/(q−2)) · (T/π) Σ_{n≤X, (n,q)=1} a_n² g(y_n) + O(L²X·-error as in the paper)
      = (T/π) Σ_{n≤X} a_n² g(y_n) · (1 + O(1/q)) + O((log q)²/q),

*the last error from the omitted n = q^k terms; this is the paper's 𝒟,
with l in place of log(T/2π), i.e. the (b + λ²J)-shape feeding H(λ).*

> **⚠ Repair 13/8 (referee B):** the original "case (i) verbatim"
> argument for case (iv) was FAULTY (the class ±m̄ can have a
> small least element; the +1 term costs a power of q) — and at the
> endgame choice λ(q), T = polylog one has X < q/2, so cases (i)–(iii) are
> EMPTY: the entire burden is case (iv). Repaired via the mn ≥ q−1 weight +
> ap_rsqrt_sum_le_of_lb + m̄-cycling/Cauchy–Schwarz (alternatively
> divisor counting on mn = kq±1). Full text: the article, case (iv).
> Lean sharpening of the case queued (the engines exist).

**Lemma 4.4 (congruence off-diagonal; the certified weights).** *Each
opposite-sign pair (m,n), m ≠ n, enters the reduced double integral with
weight at most 2πbL·min(T, 2/|log(m/n)|) (the paper's (5.10): the inner
τ'-integral over an interval of length ≤ T against (n/m)^{iτ'}, and
|α_n^±| ≤ πbL); each same-sign pair with weight ≤ 2πbL·2/log(mn) ≤ CL.
The classes surviving Lemma 4.2 are m ≡ εn and mn ≡ ε (mod q),
ε ∈ {±1}. Then*

    O_cong := Σ_{classes} a_m a_n · min(T, 2/|log(m/n)|)  ≪  X(log X)³/q + √X(log X)²·q^{−1/2}.

*Proof.* By symmetry take m > n; factor 2.

(i) *Far pairs, m ≥ 2n:* weight ≤ 2/log 2. For fixed n the admissible m
form ≤ 2 APs mod q whose members are ≥ q/3 (if n ≤ q/3 then
m ≥ q − n ≥ 2q/3 in the −-class and m ≥ q + n in the +-class; if
n > q/3 then m ≥ 2n > 2q/3). Hence
Σ_m Λ(m)/√m ≤ log X(2√X/q + √3 q^{−1/2}), and summing
Σ_n Λ(n)/√n ≤ 2√X log X gives
(i) ≪ X(log X)²/q + √X(log X)² q^{−1/2}.

(ii) *Near pairs, n < m < 2n, class m ≡ n (mod q):* m = n + kq,
1 ≤ k ≤ n/q, and log(m/n) ≥ kq/(2n), so the weight is ≤ 4πbL·n/(kq)·-scaled;
with 1/√(mn) ≤ 1/n and Λ(m) ≤ log X,
Σ_n Λ(n) Σ_{k≤n/q} (log X)/(kq) ≪ X(log X)²/q by Chebyshev and
Σ 1/k ≤ log X.

(iii) *Near pairs, class m ≡ −n (mod q):* here m + n = kq, and — a case
invisible to cruder bookkeeping — the pair can be *nearly diagonal*:
m − n = kq − 2n can be as small as 1 (e.g. adjacent integers around
kq/2). Fix k (so n ≍ kq/2, at most one pair per (k, j), j := m − n).
No T-cap split is needed: for j ≤ n one has log(m/n) = log(1 + j/n) ≥
j/(2n), so the weight obeys min(T, 2/log(m/n)) ≤ 4n/j *uniformly*, and
Σ_{j≤n}(4n/j)(1/n) = 4Σ 1/j ≤ 4(1 + log X) by the harmonic bound alone:
per k this gives ≪ (log X)³, and summing over k ≤ 2X/q:
≪ X(log X)³/q. *(An earlier version split at j ≍ n/T and tracked a
T-saturated region; formalizing the argument in Lean
(`half_le_log_one_add`, `near_diag_weight_le`, `near_diag_sum_le`,
Appendix A.5) revealed the split to be unnecessary — same final
bound.)*

(iv) *Same-sign classes mn ≡ ±1 (mod q):* weight ≤ CL = O(l); for fixed
m the n's form one AP mod q: the counting of (i) applies verbatim.

Total: ≪ X(log X)³/q + √X(log X)² q^{−1/2}. ∎

**Lemma 4.5 (the −1/(q−2) corrections).** *The full non-congruence sums
carry coefficient −1/(q−2) and are bounded exactly as in the paper's
Prop. 5.6 (Montgomery–Vaughan, its Lemma 5.2, in its only appearance):
𝒪₁-type ≪ L²X/(q−2), 𝒪₂-type ≪ XL/(q−2).*

**Lemma 4.6 (cross terms).** *Parity-resolved (Lemma 4.2), the averaged
μ_κ×P terms live on n ≡ ±1 (mod q):
≪ lL·log X·(√X/q + q^{−1/2}) + (q−2)^{−1}·l√X (the paper's Prop. 5.7
value), all negative powers of q times polylog.*

**Proposition 4.7 (collected).** *With the above,*

    avg_χ tr G̃_χ² = (TL/2π)(ℓ₁² + L²/3)·(1 + O(𝓔_q)),
    𝓔_q ≪ w/L + l⁻¹log l·-terms (the paper's 𝓔_T-shape with l = log(qT/2π))
          + q^{λ−1}T^λ (log q)³ + q^{(λ−1)/2} T^{λ/2}(log q)²·(main-term-normalized).

*With λ = 1 − 1/loglog q every q-power term is
≤ e^{−log q/(2 loglog q)}(log q)^{O(1)} → 0 faster than any power of
log q.*

## 5. Assembly

Per character, Lemmas 2.1–2.5 give (the paper's (4.6) with θ₀, D₀ of
Cor. 2.5)

    s₁(χ) ≥ 4 tr Ĝ_χ − ‖Ĝ_χ‖²_F − 2N_χ(T,2T) − O(θ₀L^{−1}(1+‖Ĝ_χ‖_F) + D₀ l).

Average over χ; insert Lemma 3.1 and Prop. 4.7; normalize as in the
paper's §6 (λ₁ = L/ℓ₁):

    avg s₁ ≥ (4 − 2 − (1/λ₁ + λ₁/3))·avgN·(1 + O(𝓔_q + 𝓔₁)) − O(D₀l + θ₀·√(avgN))
           = (H(λ₁) − o(1))·avgN,

and H(λ₁) = H(1 − 1/loglog q + O(1/ℓ₁)) = 2/3 − O(1/loglog q). The
N₀^s and N_d statements follow as in the paper's Thm B/C proofs
(Prop. 4.4(i),(iii) averaged). ∎(modulo GAPs)

## 6. Numerical verification (summary)

| claim | check | result |
|---|---|---|
| per-χ Weil identity (zero side = μ_κ + P_{X,χ}) | q = 19..163, all non-principal χ | median 4·10⁻⁷ (`dirichlet_sweep.py`) |
| orthogonality collapse of avg P | q = 19, 101 (empty n≡1 class) | rms ratio tracks 1/(q−2) |
| Lemma 3.1's n ≡ 1-term | q = 43 (173), q = 163 (653) | measured amplitude = predicted (653: 0.054 vs 0.057) |
| Lemma 4.2 parity structure | q = 43: 128 = 2⁷ ≡ −1 | rms 0.0908/0.0906 vs 0.0893 predicted |
| Lemma 2.3 decay (ϱ_B) | ramp transform, β ≤ 2000 | e^{2.85−1.444√β}, R² = 0.995 |
| Lemma A.1 Cauchy bound | exact P_k-recursion, k ≤ 16 | ‖h^{(k)}‖ ≤ (k!)²9^k, margin ≥ 16× |
| Lemma 2.4 contrast | tail sums at T = 600 | Gevrey/C³ advantage 7400× at D₀ = 160 |
| Prop. 4.7 main term | avg ‖Ĝ‖²/N, q ≤ 163 | 1.28–1.35 vs 4/3 (finite-size) |
| Appendix D (composite) | q = 45: 12 primitive χ | Weil 4·10⁻⁷; Möbius identity to 3·10⁻¹⁶ |

## 7. Declared gaps

* **[GAP-A: closed]** — Lemma 2.3 and Appendix A (rigorous c = 2/3 with
  explicit C_ϱ for the integral-of-bump ramp; measured c = 1.444).
* **[GAP-B: closed]** — Appendix B (the conductor enters μ_κ only as the
  additive constant log(q/π)/2π, so all τ-variation estimates are the
  ζ-case verbatim; integrals verified uniformly for q up to 10⁶).
* **[GAP-C: closed]** — Appendix C (the family average is a finite sum;
  absolute convergence per character; threshold arithmetic with our
  θ₀, D₀).
* **Scope (narrowed):** composite moduli are handled in Appendix D
  (any q ≢ 2 mod 4, at the cost of q^{o(1)}-factors). The endgame
  constant O(1/loglog q) is not optimized.
* **Meta-gap (the remaining one):** no step here has been refereed, and
  only the analytic core of Appendix A is formalized (A.5); the
  numerical checks constrain but cannot certify the analysis. In the paper's own standard, this document is at the stage
  its Appendix C calls "past the point where more of me looking at it
  adds information: it needs a human analytic number theorist."

## Appendix B. Conductor-uniform archimedean estimates (closing GAP-B)

**B.1 (Structure).** μ_κ(τ) = (2π)^{−1}log(q/π) + m_κ(τ),
m_κ(τ) := (2π)^{−1} Re ψ(1/4 + κ/2 + iτ/2). The conductor enters only
through the additive constant, so every bound on the τ-variation of μ_κ
(monotonicity, derivatives, Riemann-sum errors, the |μ(τ)−μ(τ')| ≪
|τ−τ'|/T step of Prop. 5.5) is *identical to the ζ-case and q-free*.

**B.2 (Monotonicity, positivity, pointwise shape).** From
ψ(z) = −γ + Σ_{n≥0}[1/(n+1) − 1/(n+z)]:
Re ψ(a+is) = −γ + Σ_{n≥0}[1/(n+1) − (n+a)/((n+a)²+s²)], and each
summand is even and increasing in |s|: m_κ is even and increasing in
|τ|. Also μ_κ(0) ≥ (2π)^{−1}(log(q/π) + ψ(1/4)) > −1 for q ≥ 3
(ψ(1/4) = −γ − 3log2 − π/2 ≈ −4.227), the analogue of the paper's
(2.8). Stirling gives m_κ(τ) = (2π)^{−1}log(|τ|/2) + O(1/(1+τ²)) with
κ-dependence O(1/(1+τ²)) (since ∂_a Re ψ(a+it) = Re ψ′(a+it) ≪
a/(a²+t²)), and |μ_κ′(τ)| ≪ 1/(1+|τ|) ≤ 1/T on I: the paper's (2.8),
uniformly in q, κ.

**B.3 (Integrals; the paper's (2.10)) — now fully analytic.** By the
Binet/Stirling remainder (|ψ(z) − log z + 1/(2z)| ≤ 1/(6|z|² cos³(arg z/2))
for Re z > 0; here z = 1/4 + κ/2 + iτ/2 with |z| ≥ τ/2 and
cos(arg z/2) ≥ cos(π/4), so the remainder is ≤ 2/(3τ²)·2^{3/2} ≤ 2/τ²),
together with |log|z| − log(τ/2)| ≤ (2a/τ)²/2 ≤ 9/(8τ²) (a ≤ 3/4)
and |Re(1/(2z))| = a/(2|z|²) ≤ 3/(2τ²):

    |μ_κ(τ) − (2π)^{−1} log(qτ/2π)| ≤ (2π)^{−1}·(2 + 9/8 + 3/2)/τ²
                                     ≤ 1/τ²        (τ ≥ 1),

explicitly and uniformly in q, κ. Hence, using
∫_T^{2T} log(qτ/2π) dτ = Tℓ₁ exactly and
∫_T^{2T}(log(qτ/2π))² dτ = T(ℓ₁² + c₂) with
c₂ := ∫_1^2 (log u − (2log2 − 1))² du = 2(log 2)² − ... ≤ 0.039
(the dyadic log-variance, an absolute constant):

    ∫_T^{2T} μ_κ = (T/2π)ℓ₁ + E₁,      |E₁| ≤ 1/(2π)·(1/T),
    ∫_T^{2T} μ_κ² = (T/4π²)ℓ₁²(1 + θ), |θ| ≤ (c₂ + 2ℓ₁/T + 1/T²·..)/ℓ₁²
                                        = O(l^{−2}),

with every constant explicit; the cross term 2∫(main)(err) is
≤ 2·(l/2π)·(1/T) and the square of the error ≤ 1/(3T³). The former
numerical verification (q = 19, 163, 10⁶+3, both parities; 10⁻⁴
absolute resp. 1.6·10⁻³ relative agreement) now serves as
corroboration only. **GAP-B is closed analytically.**

**B.4 (Zero counting; citation).** N_χ(t+1) − N_χ(t) ≤ A₀ log(q(t+3))
and N_χ(T,2T) = (T/2π)ℓ₁ + O(log qT), uniformly in χ mod q: the
classical conductor-aware Riemann–von Mangoldt bounds (Montgomery &
Vaughan, *Multiplicative Number Theory I*, Thm 14.5; Iwaniec–Kowalski
Thm 5.24). Cited, not reproved.

## Appendix C. Interchanges and thresholds (closing GAP-C)

**C.1.** The family average is a finite sum over q−2 characters, and for
each χ the double integral in Lemma 4.1 converges absolutely: |K(τ,τ')|
≤ Σ_k ψ(τ−τ_k)ψ(τ'−τ_k) with ψ integrable (Appendix A gives ψ(r) ≪
(1+wr)r^{−1}e^{−(2/3)√(wr)}, stronger than the paper's r^{−2}), and
|ν_{X,χ}| ≤ l + 4√X pointwise. Hence the average commutes with the
integrals and with the ℰ₁/ℰ₂-splitting, which may then be estimated
against the averaged kernel avg_χ[ν_χ(τ)ν_χ(τ')]. That kernel is ≪ l²
pointwise: the diagonal contributes Σ_{n≤X}Λ(n)²/n ≪ l² (Lemma 5.1 of
the paper), the congruence terms ≪ l²·q^{(λ−1)/2}-small by the counting
of Lemma 4.4's proof applied with the trivial weight, and the
−1/(q−2)-term ≪ X/q = q^{λ−1}T^λ = o(1) for λ = 1 − 1/loglog q.

**C.1′ (the averaged end-effect estimate, written out — the full
Lemma 5.4-port).** The paper's Lemma 5.4 bounds the two end effects
in passing from the lattice sum to the double integral: with
K_d(τ,τ′) := Σ_{0≤k<d} φ̂(τ−τ_k)φ̂(τ′−τ_k) and K_∞ its bi-infinite
extension,

    ℰ₁ := ∬ (K² − K_∞²)·ν(τ)ν(τ′)   [= −K_out(K + K_∞)-kernel,
          bounded via the paper's (5.7): |K² − K_∞²| ≤ 2aL²|K_out|],
    ℰ₂ := the I′-truncation error.
    (Kernel corrected 14/8 — the earlier "(K_∞ − K_d)²" display was
    wrong algebra; bilinearity and the final estimate unchanged.)

Both are BILINEAR in (ν, ν′), so for the family average we may write
avg_χ ℰ_i[ν_χ, ν_χ] = ℰ_i-functional applied to the averaged kernel
W(τ,τ′) := avg_χ[ν_χ(τ)ν_χ(τ′)] (finite sum; C.1). The paper's proof
of Lemma 5.4 uses only (a) the envelope |φ̂(r)| ≤ ψ(r) with ψ
integrable and decaying (our Appendix A envelope is stronger than the
r^{−2} it needs), and (b) a POINTWISE bound |ν(τ)ν(τ′)| ≤ B² on the
relevant region. Per character B ≈ l + 4√X is fatal; but by C.1 the
averaged kernel obeys |W(τ,τ′)| ≤ B̄(τ)B̄(τ′) with B̄(τ)² ≪ l² +
log(2+|τ|/T) — the archimedean μ_κ grows logarithmically in |τ|, so
the bound is NOT uniform on all of ℝ² but the growth is absorbed by
the stretched-exponential envelope exactly as in Lemma 2.4 (fix
after review); the prime part of the kernel is ≪ l² by the diagonal
Σ Λ²/n ≪ l² plus congruence classes o(1) — where the mn ≡ ±1
classes use the REPAIRED case-(iv) counting (cycling + CS; see
Lemma 4.4's updated proof), not the retired verbatim-case-(i) claim. Substituting B̄² for B² in the paper's display
verbatim: the lattice-tail piece is
≪ B̄²·L·Σ_{k≥d or k<0} sup-envelope-mass ≪ l²·L·e^{−c√(w·2πd/L·..)}-
tail ≪ l²L·(qT)^{−K′} (the Gevrey tail at distance ≥ the window
length), and the boundary piece is ≪ B̄²·L³·(envelope-mass beyond
D₀) — collected: ℰ₁ + ℰ₂ ≪ L³ l²·(log-factors), which against the
main term L²·Tl is o(1) for T ≥ (log q)^{1+ε}. This is the display
claimed in Lemma 4.1; no step used a per-character pointwise bound. ∎

**C.2.** The paper's Prop. 4.5 (thresholded counts) and the error
assembly of its (4.6) use exactly two norms of the far-zero block —
‖Ê‖ ≤ θ₀ and ‖Ê‖₁ ≤ (same chain) — both supplied by Lemma 2.4, plus
N(I′\I) ≪ D₀·log(qT) from B.4. With θ₀ ≤ (log q)^{−K} (any fixed K, by
Cor. 2.5) and D₀ ≍ l²: the (4.6)-error O(θ₀L^{−1}(1+‖Ĝ_χ‖_F) + D₀l) is
≪ (log q)^{−K}√(Tl) + l³ = o(Tl) = o(avg N). ∎

## Appendix D. Composite moduli

Let q ≢ 2 (mod 4) (else there are no primitive characters), and average
over the φ*(q) = Σ_{d|q}μ(q/d)φ(d) primitive characters mod q. Three
changes, none structural:

**D.1 (character sums).** For (n, q) = 1,

    Σ*_{χ mod q} χ(n) = Σ_{d|q} μ(q/d) φ(d) 1_{n≡1 (mod d)}

(Möbius over conductors; note *no* χ₀-correction — the principal
character is imprimitive for q > 1). Product and parity-resolved
versions likewise carry classes m ≡ ±n (mod d) and mn ≡ ±1 (mod d),
per divisor d | q with μ(q/d) ≠ 0.

**D.2 (counting per divisor).** The trace/off-diagonal bounds of
Lemmas 3.1 and 4.4 run per divisor with weight φ(d)/φ*(q): the class
sums obey the same estimates with q ↦ d, so the extra cost is the factor

    Σ_{d|q} φ(d)/d ≤ d(q) = q^{o(1)},   and   φ*(q) = q·Π_{p|q}(1 − 2/p or (1−1/p)²) ≫ q·3^{−ω(q)} = q^{1−o(1)},

whence every error term of the prime-q case survives with a q^{o(1)}
slack — absorbed by λ = 1 − 1/loglog q exactly as before. The zero side
(§2) is untouched: primitive χ mod q has conductor exactly q.

**D.3 (numerical check at q = 45 = 9·5).** `dirichlet_composite.py`: the
12 primitive characters (CRT indices j ∈ {1.2.4.5}, k ∈ {1.2.3}, parity
κ = j+k mod 2, φ*(45) = 24−8−6+2 = 12) have rotated Z-functions real to
1.8·10⁻⁸ (validating the composite Gauss-sum/parity bookkeeping) and
satisfy the per-character Weil identity to median 4.0·10⁻⁷ (max
5.9·10⁻⁷) in the window [18, 47], conductor-L = 5.450, X = 233. The
primitive-averaged prime density equals the D.1 Möbius combination
24·1₄₅ − 8·1₁₅ − 6·1₉ + 2·1₃ to machine precision (rms difference
2.8·10⁻¹⁶), and — as D.2 predicts — the composite collapse is weaker
than at prime q (rms 0.18: the d = 3 class carries weight 2/12), while
remaining q^{−1+o(1)}-small asymptotically.

**Conclusion:** Theorem* extends to all q ≢ 2 (mod 4) with identical
shape and q^{o(1)}-degraded constants.

## Appendix A. The Gevrey strip bound (proof of Lemma 2.3)

**A.1 (Cauchy bound for the core factor).** Let h(t) = e^{−1/t} for
t > 0, h(t) = 0 for t ≤ 0. For t > 0, h extends analytically to the disk
|z − t| ≤ t/2, on whose boundary Re(1/z) = Re z/|z|² ≥
(t/2)/((3t/2)²) = 2/(9t). By Cauchy's integral formula,

    |h^{(k)}(t)| ≤ k! (t/2)^{−k} e^{−2/(9t)}.

The function t ↦ t^{−k}e^{−2/(9t)} is maximized at t = 2/(9k) with value
(9k/2)^k e^{−k}, so ‖h^{(k)}‖_∞ ≤ k!(9k)^k e^{−k} ≤ (k!)²·9^k, using
k^k e^{−k} ≤ k!. *(Verified against the exact recursion
P_{k+1} = s²(P_k − P_k′), h^{(k)}(t) = e^{−1/t}P_k(1/t), for k ≤ 16:
the bound holds with factor ≥ 16 to spare and the true growth is
‖h^{(k)}‖ ≈ (k!)²·(1.56)^k; `gevrey_constants.py`.)*

**A.2 (bump norms).** The ramp derivative is ϱ_B′(t) = h(t)h(1−t)/I_b,
flat to all orders at t ∈ {0, 1}. By Leibniz and A.1,

    ‖(h(·)h(1−·))^{(k)}‖_∞ ≤ Σ_j C(k,j)(j!)²9^j((k−j)!)²9^{k−j}
                            = 9^k k! Σ_j j!(k−j)! ≤ (k+1)(k!)²·9^k.

**A.3 (transform decay).** For β > 0 and every k ≥ 1, k-fold integration
by parts (all boundary terms vanish by flatness) gives
|J(β)| := |∫₀¹ ϱ_B′(t)e^{−iβt}dt| ≤ ‖(ϱ_B′)^{(k)}‖_∞ β^{−k} ≤
I_b^{−1}(k+1)(k!)²(9/β)^k. With (k!)² ≤ e²k^{2k+1}e^{−2k} and the choice
k = ⌊√(β/9)⌋ (so (9k²/β)^k ≤ 1),

    |J(β)| ≤ I_b^{−1} e² (k+1) k e^{−2k} ≤ C₀ (1+β) e^{−(2/3)√β},
    C₀ := e⁴/I_b ≤ 7.8·10³.

For complex argument β = β_r − iβ_y with |β_y| ≤ w/2 ≤ 1/2, the same
chain carries the extra factor sup_{[0.1]}|e^{−iβt}/e^{−iβ_rt}| =
e^{|β_y|} ≤ e^{1/2}, and |β| ≥ β_r.

**A.4 (assembly).** φ′ is supported on the two ramps, where
φ′(u) = ∓w^{−1}ϱ_B′((L/2 ∓ u)/w). One integration by parts and the
substitution u = ±(L/2 − wt) give, for z = r − iy, |y| ≤ 1/2,

    |φ̂(z)| ≤ |z|^{−1} Σ_± |∫₀¹ ϱ_B′(t) e^{izw t·(∓1)}dt| · e^{|y|L/2}
            ≤ 2 e^{|y|L/2} e^{1/2} C₀ (1 + w|r|) |r|^{−1} e^{−(2/3)√(w|r|)},

using |z| ≥ |r| and A.3 at complex argument. This is Lemma 2.3 with
C_ϱ = 2e^{1/2}C₀ ≤ 2.6·10⁴. ∎

**A.5 (Machine verification).** The analytic inequalities of A.1 and A.3
are formalized and checked in Lean 4 + Mathlib
(`lean/ZetaGap/ZetaGap/CauchyEnvelope.lean`, compiles with zero errors):

* `pow_self_le_exp_mul_factorial` : k^k ≤ e^k·k!
* `pow_mul_exp_neg_le` : s^k e^{−as} ≤ (k/(ae))^k (the Laplace maximum)
* `cauchy_envelope_bound` : k!·(2/t)^k·e^{−2/(9t)} ≤ (k!)²·9^k
* `ap_count_le` : #{n ≤ X : n ≡ a (q)} ≤ X/q + 1
* `sum_inv_sqrt_le` : ∑_{i<J} 1/√(i+1) ≤ 2√J
* `ap_rsqrt_sum_le` : ∑_{n≤X, n≡a (q)} n^{−1/2} ≤ 2√X/q + 1 —
  **the complete analytic engine of Lemma 4.4(i)**, sorry-free

And in `Lemma44.lean` (the Λ-weighted layer, likewise sorry-free):

* `ap_vonMangoldt_sum_le` : ∑_{n≤X, n≡a(q)} Λ(n)/√n ≤ log X·(2√X/q+1) —
  the bound quoted in Lemmas 3.1 and 4.4(i)
* `vonMangoldt_sum_le` : the q = 1 case
* `far_pairs_sum_le` : **Lemma 4.4 case (i) in full** — the far-pair
  double sum ≤ (log X)²(2√X/q+1)(2√X+1)
* `near_pairs_assembly` : **case (ii)'s engine** — the k-sum against
  harmonic numbers, ≤ ψ(X)·(1+log X)/q with ψ symbolic
* `sum_vonMangoldt_le` + `near_pairs_bound` : case (ii) end-to-end with
  Mathlib's Chebyshev bound — ≤ (log 4 + 4)·X·(1+log X)/q, explicit
* `half_le_log_one_add` : the weight reduction log(1+u) ≥ u/2
* `near_diag_weight_le`, `near_diag_sum_le` : **case (iii)'s engine** —
  the near-diagonal weight ≤ 4n/j uniformly (no T-cap split; a
  formalization-found simplification) and its harmonic j-sum
* `same_sign_pairs_sum_le` : **case (iv)** for an arbitrary
  residue-choice function a(m) — covers mn ≡ +1 and −1 at once
* `ap_rsqrt_sum_le_of_lb`, `ap_rsqrt_sum_mem_le` : class-lower-bound
  refinements ≤ 2√X/q + n₀^{−1/2} — supply the q^{−1/2}-term of
  cases (i)/(iv), which the crude `+1`-version does not
* `far_class_lower` : the far-class arithmetic — m ≡ n (q), m ≥ 2n ⟹
  m ≥ q+1 (sharper than the prose's q/3, via divisibility)
* `far_pairs_sum_le_sharp` : case (i) with the q^{−1/2}-term:
  ≤ (log X)²(2√X/q + (q+1)^{−1/2})(2√X+1)
* `harmonic_Icc_le`, `ap_inv_sum_le` : the AP-harmonic engine
  Σ_{j≡r(q)} j⁻¹ ≤ 1 + (1+log n)/q for case (iii)'s congruence version
* `cycle_inv_sum_le` : the j₀-cycling engine —
  Σ_{n≤X} 1/max(1, (cn mod q)) ≤ (X/q+1)(2+log q) via fiber partition
  and coprime cancellation; the last engine of case (iii)'s Λ-assembly
* `lemma44_total` : **the collecting theorem** — cases (i)-sharp, (ii)
  and (iv) summed to the draft's bound in one display (case (iii)
  since closed end-to-end by `opp_sign_near_pairs_le`)

The theorem itself is formally *stated* in `FamilyTheorem.lean`
(`family_averaged_two_thirds`, against Mathlib's analytically continued
`DirichletCharacter.LFunction`, counting conventions as in the paper's
own Lean repository; one intentional `sorry` — the statement is the
specification the remaining §2–§5 formalization would discharge).

And in `Lemma42.lean` (the character sums, over ℂ, via Mathlib's
`DirichletCharacter` orthogonality):

* `sum_nonprincipal_characters` : Σ_{χ≠χ₀} χ(a) = φ(q)·1_{a=1} − 1
* `sum_nonprincipal_char_pairs` : Σ_{χ≠χ₀} χ(a⁻¹)χ(b) = φ(q)·1_{a=b} − 1
* `parity_dichotomy`, `char_neg`, `sum_even_characters`,
  `sum_odd_characters` : the parity-resolved orthogonality
  2·Σ_{χ even/odd} χ(a) = φ(q)(1_{a=1} ± 1_{a=−1}) — R6's ±1-class
  structure machine-checked

And in `FamilyTheorem.lean` (the specification layer):

* `Hfun_le`, `Hfun_endgame` : the proportion function H(λ) ≤ 2/3 on the
  band, and H(1−δ) ≥ 2/3 − 2δ — the λ → 1⁻ endgame arithmetic, proved
* `conductor_eq_iff_ne_one`, `sum_primitive_characters_of_prime` : for
  prime q, primitive = non-principal, and **Appendix D.1's Möbius
  identity is a theorem** (bridged to the orthogonality above)
* `conductor_changeLevel_of_isPrimitive`, `sum_conductor_fiber`,
  `sum_primitive_characters_nat`: **Appendix D.1 proved end-to-end**
  (conductor partition → induction bijection → Möbius inversion);
  the conductor-invariance step specializes Mathlib's
  `conductor_changeLevel`
* `family_averaged_two_thirds` (the main theorem): formally *stated*,
  the one intentional `sorry` — the specification the remaining §2–§5
  formalization would discharge

And in `FamilyTheorem.lean` / `PartII.lean` (the Part II layer,
2026-08-12):

* `gue_integral_left`, `gue_integral_right`, `certificate_support_two` :
  the 11/12 headline arithmetic, 2 − (1/2 + ∫₀¹(1−α/2)α + ∫₁²(1−α/2))
  = 11/12, with the integrals as genuine interval integrals
* `two_pow_card_primeFactors_le`, `card_primeFactors_le_log`,
  `mem_primeFactors_iff_modEq`, `congruent_prime_moduli_le` : the
  q-averaging kernel — a fixed off-diagonal pair survives for at most
  log₂(m−n) prime moduli
* `family_bilinear_orthogonality` : the M(d) engine of the outlook
  section as an exact finite identity — Σ_{χ≠χ₀}(Σa·χ)(Σb·χ⁻¹) =
  φ(q)·Σab − (Σa)(Σb) for unit-supported weights
* `char_inv_eq_conj`, `family_mean_square`, `family_mean_square_le` :
  χ(y⁻¹) = conj χ(y) on units, hence the mean-square form
  M(q) = φ(q)·Σ|a|² − |Σa|² and the unconditional diagonal bound
  M(q) ≤ φ(q)·Σ|a|² — the exact shape replacing CLLR's GRH sites at
  support α ≤ 1

**Tally: 70 theorems, 69 fully proved, ONE intentional specification
sorry (the main theorem, by design until §2–§5 are formalized); the
project builds green. The composite-q Möbius identity (Appendix D.1)
is now fully machine-proved, including the conductor-invariance-
under-induction step.**

Not yet formalized: the Cauchy-integral wiring of A.1 (classical,
cited) and the analytic §2–§5 machinery. **Lemma 4.4 is now
machine-proved in ALL FOUR cases** (case (iii) assembled Aug 13
night: `ap_inv_sum_split` + `case3_class_eq` +
`opp_sign_near_pairs_le` — the j₀-cycling Λ-assembly end-to-end). Every raw counting and summation inequality of Appendix A,
Lemma 4.4(i)–(ii)/(iv), and the Part II mean-square layer is
machine-checked.

## Part II (outlook): the family window at support 2 and the 11/12 target

Everything above ("Part I") exports the paper's 2/3 to the family at
bandwidth λ → 1. The day-after investigation (2026-08-12; details and
tables in `gevrey-family.md` §4c) found that the family setting should
support far more:

**The measured window (re-based Aug 13; deficit resolved Aug 14).**
Two independent statistics, now on 48 prime conductors ≤ 701: (i)
the Fejér pair-correlation statistic — the clean triangle-kernel
measurement — follows the GUE-saturated form 1 + 1/(3α²),
decisively rejecting the |β|-continuation for α ≥ 1.5. The
sub-unity amplitude (R−1)/(GUE−1), long logged as "0.82 constant",
DISSOLVED under per-modulus analysis (`fejer-deficit-analysis.md`):
it is a mechanical window–kernel deficit of 4.6 % (Fejér 1/x²-tail
vs. the truncation window; CUE-MC 0.954 ± 0.001, α-oberoende) plus
a genuine arithmetic finite-conductor term ≈ −κ/ℓ that drifts:
per-q ratio 0.67 → 0.86 over q = 29 → 701 (4.7σ trend; the pooled
statistic had masked it). At α = 1 the exact Λ²-diagonal prediction
0.856 matches the measured 0.859 within 1σ, and the q = 503/701
points were predicted before their zeros were computed; (ii) the Gabor-moment ratio
diagnostic, whose earlier "0.1% agreement" with a taper-bookkeeping
formula was shown by synthetic CUE calibration (12 seeds,
±0.0006) NOT to discriminate F-forms — that formula is neither the
GUE nor the continuation prediction. Additionally (iii): the exact per-primitive-character variance
profile over moduli d ∈ [32, 1024) follows the
Montgomery–Soundararajan law Var ∝ (log d − 0.9) with coefficient
0.977 (residuals ≤ 0.4%). Net: **the family pair correlation is
GUE-saturated already at q ≤ 307**, which is precisely the F-input
of the H₂ certificate; nothing in the truth obstructs certificates
at bandwidth up to 2 at accessible scales.

**The 11/12 consistency point.** Feeding the GUE pair correlation
F(α) = min(|α|, 1) into the rank–trace certificate at bandwidth 2 gives

    2 − (1/2 + ∫₀¹(1−α/2)α dα + ∫₁²(1−α/2)dα) = 2 − 13/12 = 11/12,

*exactly* CLLR's GRH-conditional proportion of simple zeros of primitive
Dirichlet L-functions — machine-checked in Lean
(`certificate_support_two`, with the two integrals as genuine interval
integrals). Our machinery reproduces their number when fed their F; its
N₀-reading would add *on the critical line* to *simple*.

**The GRH audit of CLLR (complete).** Six use-sites, two kinds:
zero-side (the explicit-formula reading, the normalization Lemma 1, and
Montgomery's termwise-positivity deduction) — precisely what the
paper's inertia technology replaces; and prime-side (their Lemmas 4, 7,
8: character-sum bounds at auxiliary moduli). A close reading of their
§3 collapses the prime side further: the pointwise bound of Lemma 4 is
used *only* inside the mean squares of Lemmas 7–8, so the one object
needing an unconditional bound is M(d) = Σ_{Ψ≠Ψ₀ mod d}|P(Ψ)|², P(Ψ) =
Σ_p Ψ(p)Φ(p/X)log p/√p, averaged smoothly over the auxiliary modulus d.
Orthogonality plus the elementary congruence counting of Lemma 4.4
(= "G1") closes this for support α ≤ 1; for 1 < α < 2 (X ≫ d²) it is
precisely the regime of the asymptotic large sieve of
Conrey–Iwaniec–Soundararajan — needed in exactly two error terms and
nowhere else. Crucially, the *saturation main term* (f(α) = 1 for
α > 1) is already unconditional in CLLR: it is the residue at s = 1 of
their S_{L₀} contour integral, pure arithmetic with ζ(1−s) and Euler
products. GRH enters only through error control; the unconditional
bookkeeping has simply never been needed before. 

**The dispersion frontier, quantified.** Dyadic accounting of the two
error terms (working notes §4g): with the auxiliary moduli in blocks
d ≍ E, the large sieve gives Σ_{d≍E} M*(d)/φ(d) ≪ (E + X/E)·Σ_p a_p²,
whose E-term is the true (random-phase) size; the block is within the
Q^{1+ε}/C budget exactly for E ≥ E₀ := √X = Q^{α/2}. Everything above
the crossover E₀ is unconditional for all α < 2; the hard region is
d < √X, with the fixed-character (d = O(1)) bottom Siegel–Walfisz-
limited — so the small-d pieces must be *evaluated inside the family
average* (the ALS philosophy), not bounded per modulus. Numerically
(X = 10⁶, all d ≤ 8192, character-free via the Lean-checked M(d)
identity): the measured profile is linear in E through the whole range
while the sieve allowance blows up like X/E below E₀ — a 3.6·10⁶×
gap at E = 2 against ~14× above the crossover; and the measured-to-
random-phase ratio follows the Montgomery–Soundararajan variance shape
log E/log X (0.61 measured vs 0.60 predicted at E = 4096). The truth
is benign everywhere — the wall is provability, not reality — and
below E₀ the truth has *more* cancellation than random, not less.
Consistency prediction recorded in advance: since the f(α)-main terms
are already unconditional, the dispersion evaluation must produce zero
new main terms.

**The modular theorem (zero side complete).** The program above is now
carried out on the zero side: `part2-inertia-port.md` states and
proves-in-skeleton the modularized result — under a single named
prime-side hypothesis P(λ) (family trace + second-moment asymptotics
with the saturated F), unconditionally and with no GRH anywhere,

    avg N₀^s ≥ (H₂(λ) − o(1))·avgN,   H₂(λ) = 1 − 1/(3λ²),

the *exact* Özlük–CLLR Lemma 9 function, here from Sylvester inertia
instead of Fejér positivity — monotone from H₂(1) = 2/3 to
H₂(2) = 11/12, Lean-checked at the corners and in closed form
(`certificate_closed_form`). All that separates the family from an
unconditional 11/12 is P(λ)'s hard region — the dispersion program.

**Final architecture (Aug 13 night).** The prime side has been driven
to a COMPLETE obstruction analysis (`part2-dispersion-draft.md`
§§7–10): the unconditional completion of P(λ) for any λ > 1 is
quasi-RH-hard (final verdict: all unconditional μ/Λ-savings are
sub-power; the gap is zero-location information). Its positive
product is the **strip-conditional theorem**: a zero-free strip
β > 1/λ for conductors ≤ Q^{λ−1+δ} at polylog heights — tunable and
far weaker than GRH in strip width, conductor range and height —
already yields H₂(λ) of low-lying primitive Dirichlet zeros simple
AND on the critical line; at λ → 2⁻, quasi-RH for a thin family
gives 11/12, where CLLR's full GRH gives only simplicity. The
historical work list below is retained for the record.

**Part II work list (historical).** (i) ALS-based unconditional substitutes for CLLR
Lemmas 4/7/8; (ii) the inertia port of their zero side (the family
version of the paper's §4, which Part I §2 already built at λ ≤ 1);
(iii) the q-averaged trace asymptotics at support < 2 with the
singular-series main terms evaluated (not discarded — an honest
refinement found in formalization); (iv) assembly, endgame λ → 2⁻.
Prize: **unconditionally, ≥ 11/12 − ε of low-lying primitive Dirichlet
zeros simple and on the critical line** — strictly beyond the 2/3 that
is the ceiling for ζ alone, and beyond what CLLR obtain even on GRH
(they get simplicity; the critical-line half is the inertia bonus).
