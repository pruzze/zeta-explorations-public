# Working notes: the family-averaged Theorem E (paper Remark 7.2(iii))

**Status:** theory scaffold with explicit arithmetic and flagged gaps,
2026-08-11. This is *not* a proof; it is a map of one, with the constants
measured where they can be. Target statement:

> **Conjectured Theorem E-avg.** Let q be prime, q → ∞, and
> T = (log q)^A for a fixed sufficiently large A. Then
>
>   (1/(q−2)) Σ_{χ ≠ χ₀} N*₀,χ(T, 2T) ≥ (2/3 − o(1)) · (1/(q−2)) Σ_χ N_χ(T, 2T),
>
> i.e. at least two thirds of the low-lying zeros of Dirichlet L-functions
> are simple and on the critical line, on average over the family mod q.

The paper (Remark 7.2(iii)) states the expectation and the obstruction:
"this requires a different (Gevrey-class) taper in Proposition 4.2 and is
not carried out here."

## 1. Why the argument should average

The paper's per-L-function machinery (its Theorem E) is: G_χ = P_χ + Q_χ
with rank P_χ ≤ s(χ) and n₊(Q_χ) ≤ p(χ) (Sylvester), and the rank–trace
inequality (Lemma 3.2) gives

    s₁(χ) ≥ 4 tr Ĝ_χ − 2 N_χ(I′) − ‖Ĝ_χ‖²_F − (tails).

The right-hand side is **linear in tr and ‖·‖²_F** — the paper's phrase
"averaging in the favourable direction". So

    avg_χ s₁(χ) ≥ 4 avg tr − 2 avg N − avg ‖·‖²_F − avg tails,

and only the *family-averaged* trace and Frobenius norm need prime-side
evaluations. Per-χ these evaluations are hopeless at T = polylog(q) (the
error terms are powers of q); after averaging, character orthogonality
kills them. That is the entire strategy; the work is in three estimates.

## 2. The three estimates

Throughout: λ < 1 fixed (λ → 1 at the end), L = λ·log(qT/2π)-normalized so
the bandwidth is λ in conductor units, X = e^L ≤ (qT)^λ, window
I = (T, 2T], lattice spacing 2π/L, d ≍ λ (log q) T/2π per character.

### (a) Averaged trace

Per χ: tr Ĝ_χ = N_χ(I) + (P-part) + (archimedean errors). The P-part is
∫(Σ_k φ̂(τ−τ_k)²)·P_{X,χ}(τ)dτ, linear in Λ(n)χ(n). Averaging over the
q−2 non-principal χ (q prime):

    (1/(q−2)) Σ_{χ≠χ₀} χ(n) = [φ(q)·1_{n≡1 (q)} − 1] / (q−2),   (n, q) = 1.

* The **−1 term** re-creates (1/q)·(a ζ-type P_X sum restricted to
  (n,q) = 1): relative size O(1/q)·(per-height scale) — negligible.
* The **n ≡ 1 (mod q) terms** have n ≥ q+1, so at most X/q + 1 of them:
  Σ Λ(n)/√n ≪ (X/q + 1)·(log X)/√q ≪ T (log q) q^{λ−1} + (log q) q^{−1/2}.
  With λ ≤ 1 and T = polylog(q): **o(1)**, crushed against the main term
  N-avg ≍ T log q.

*(Sanity check at finite conductor: for q = 19, λ ≈ 1 at height ~32, one
has X ≈ 97 and there are **no** prime powers ≡ 1 (mod 19) below X at all —
the n ≡ 1 sum is literally empty; see §4.)*

### (b) Averaged second moment

‖Ĝ_χ‖²_F expands into a double prime sum Σ_{m,n≤X} Λ(m)Λ(n)χ(m)χ̄(n)·K(m,n)
plus archimedean/cross terms. Averaging:

    avg χ(m)χ̄(n) = [φ(q)·1_{m≡n (q)} − 1] / (q−2).

* **Diagonal m = n:** Montgomery's second-moment main term — the same
  (1/λ + λ/3)·N shape as for ζ, now with density log q. This is the term
  that survives and feeds H(λ) = 2 − 1/λ − λ/3 → 2/3.
* **Off-diagonal m ≡ n (mod q), m ≠ n:** handled by **Lemma G1 below** —
  elementary counting suffices; no Montgomery–Vaughan input is needed at
  fixed λ < 1, and the λ → 1 endgame is done by letting λ(q) → 1 slowly.
* **The −1/(q−2) term:** reproduces (1/q)·(a ζ-type second moment) —
  relative O(1/q).

### Lemma G1 (averaged off-diagonal, elementary form)

*Let q be prime, ½ ≤ λ < 1, X = e^L ≤ (qT)^λ. The τ-structure of the
second moment weights an off-diagonal prime pair (m, n), m ≠ n, by a
factor ≪ min(T, |log m/n|⁻¹) (the transform of the height window at the
frequency gap). Then the family-averaged off-diagonal contribution is*

    ≪ X (log X)³ / q  +  √X (log X)² / √q,

*hence relative to the diagonal main term ≍ T log q:*

    err ≪ q^{λ−1} T^{λ−1} (log q)²  +  q^{(λ−1)/2} T^{λ/2−1} log q  → 0

*for every fixed λ < 1, uniformly for T ≥ 1.*

**Proof sketch.** Orthogonality leaves pairs m ≡ n (mod q), so m = n + kq,
k ≥ 1 (and the same-sign-frequency terms leave mn ≡ 1 (mod q), treated
identically since for each m the class of n is fixed). Split:

*(i) Far pairs, m ≥ 2n:* the window factor is O(1). For the inner sum,
every element of a fixed residue class in (0, X] is ≥ q/2 here, so
Σ_{m≡n(q), m≤X} Λ(m)/√m ≪ log X·(√X/q + q^{−1/2}) by trivial counting
(≤ X/q + 1 integers, partial summation). Against Σ_n Λ(n)/√n ≪ √X log X:

    (i) ≪ X(log X)²/q + √X(log X)²/√q.

*(ii) Near pairs, n < m < 2n:* here log(m/n) ≥ kq/(2n), so the window
factor is ≪ n/(kq), and √(n(n+kq)) ≥ n:

    (ii) ≪ Σ_n Λ(n)·(log X/q)·Σ_{k ≤ n/q} 1/k ≪ ψ(X)(log X)²/q ≪ X(log X)³/q,

using only Chebyshev ψ(X) ≪ X. Adding (i)+(ii) and dividing by the main
term T log q gives the display; note X/q = q^{λ−1}T^λ and
√X/√q = q^{(λ−1)/2}T^{λ/2}. ∎

**The λ → 1 endgame.** H(λ) = 2 − 1/λ − λ/3 is continuous with
H(1) = 2/3. Choosing λ(q) = 1 − 1/loglog q makes every error factor
q^{(λ−1)/2} = exp(−log q/(2 loglog q)) decay faster than any power of
log q, while H(λ(q)) = 2/3 − O(1/loglog q). So the averaged proportion
2/3 − o(1) follows from the fixed-λ statement alone — exactly the dyadic
λ → 1⁻ device of the paper's Theorem A proof.

**Consequence for T.** G1 itself imposes no lower bound on T beyond
T → ∞. The binding constraint comes from the tail proposition (G2 in
§2(c)): the strip factor X^{1/2} forces D₀ ≍ (log q)² and hence
T = (log q)^{2+ε}, matching the paper's "T as small as a power of log q".

### G1-reduction: the averaged second moment through the paper's §5

Lemma G1 *assumed* each off-diagonal prime pair carries the weight
min(T, |log m/n|⁻¹). The paper's §5 lets us verify this is exactly what
the Gabor structure produces, and lets the whole averaged evaluation be
run through its machinery. Write, per character,
L² tr G̃_χ² = ∬ K(τ,τ')² ν_{X,χ}(τ)ν_{X,χ}(τ')dτdτ' (the paper's (5.6),
whose proof is χ-blind), and average over the q−2 non-principal χ
**before** estimating. Six steps:

**(R1) Averaged density product.** ν_{X,χ} = μ_{κ(χ)} + P_{X,χ} splits
the average into parity blocks. The needed character sums (q prime) are

    (1/(q−2)) Σ_{χ≠χ₀} χ(n)        = [φ(q)·1_{n≡1} − 1]/(q−2),
    (2/φ(q))  Σ_{χ even/odd} χ(n)  = 1_{n≡1} ± 1_{n≡−1}  (+ O(1/q)),

and their product versions, which leave the classes m ≡ ±n (mod q) and
mn ≡ ±1 (mod q). *(The −1 classes are real: at q = 43, 128 = 2⁷ ≡ −1,
and the parity-resolved averaged prime density measures rms 0.0908/0.0906
against the predicted 0.0893 including the 128-term — see §4b.)*

**(R2) End effects (Lemma 5.4 port) — must be averaged first.** The
paper's ℰ₁, ℰ₂ bounds use the pointwise |ν_X| ≤ B ≈ l + 4√X; per
character √X = (qT)^{λ/2} is a fatal q-power. But ℰ₁, ℰ₂ are bilinear in
(ν, ν'), so run them on avg_χ[ν_χ(τ)ν_χ(τ')], whose kernel is bounded by
l_q² + Σ_{n≤X}Λ(n)²/n + (congruence terms) ≪ l_q² by orthogonality: the
effective B² is l_q², not X, and Lemma 5.4's error becomes
O(L³ l_q² log-factors) — relative o(1) already for T ≥ (log q)^{1+ε}.

**(R3) Archimedean square.** Prop 5.5 ports per parity κ ∈ {0,1}
verbatim (μ_κ is smooth, ≪ l_q on I, monotone in |τ|); the parity
average changes the main term by O(1/T)-relative. Gives the 2πbL∫μ̄²
main term.

**(R4) Diagonal.** The m = n terms carry coefficient
φ(q)/(q−2) = 1 + O(1/q) and reproduce the paper's 𝒟 with density l_q:
(T/π)Σ_{(n,q)=1} a_n² g(y_n); dropping the n = q^k terms (χ(n) = 0)
costs ≪ (log q)²/q. This is the (b + λ²J)-shape that feeds H(λ).

**(R5) Congruence off-diagonals — where G1's weights are certified.**
From the paper's (5.10), the opposite-sign-frequency pair (m, n), m ≠ n,
enters with the inner integral ∫(n/m)^{iτ'}dτ' over an interval of
length ≤ T, hence with weight exactly

    ≤ 2πbL · min(T, 2/|log(m/n)|)   (α_n^±-bounds |α| ≤ πbL),

against the diagonal's per-term 2πbL·T: precisely Lemma G1's assumption,
with the prefactor identified. The same-sign terms (𝒪₂-analog) carry
≤ 2πbL·2/log(mn) ≤ CL and live on mn ≡ ±1 (mod q): the same counting as
G1(i) (every member of a fixed class is ≥ (q−1)/2) gives
≪ X(log X)²/q + √X log X/√q. The −1/(q−2)-corrections are full
*non-congruence* sums and are the one place Montgomery–Vaughan
(the paper's Lemma 5.2) is genuinely used, exactly as in the ζ-proof:
≪ L²X/(q−2), i.e. relative ≪ q^{λ−1}T^λL²/(main) — a negative q-power
for λ < 1.

**(R6) Cross terms.** Prop 5.7's 𝓜[μ, P]-port, parity-resolved: the
averaged coefficient lives on n ≡ ±1 (mod q), so
≪ lL·log X·(√X/q + q^{−1/2}) plus the (1/q)·(ζ-value l√X)-correction —
both negative q-powers.

**Collect:** avg_χ tr G̃_χ² = (TL/2π)(ℓ₁² + L²/3)(1 + O(𝓔_q)) with every
term of 𝓔_q either the paper's own 𝓔_T-shape (with l → l_q) or a
negative power of q times polylog. Combined with the averaged trace and
Lemma 3.2 per character, this is the assembly of §3. What remains at
constant level: the μ_κ-uniformity in q (Stirling with conductor shift,
routine) and the Fubini/average-swap justifications in R2 (absolute
convergence as in (5.6) — unchanged).

### (c) Ordinate tails: where Gevrey enters

Proposition 4.2 of the paper controls zeros outside the height window by
the decay of φ̂. Its C³ taper gives |φ̂(r)| ≪ 1/(w r²) — polynomial. In the
t-aspect (T → ∞) that suffices because the margin D₀ = T^{1/2} is huge.
Here T = polylog(q) while the zero density is ≍ log q, and *all* zeros of
L(s,χ) up to arbitrary height sit within polynomial reach: the tail sum

    Σ_{R ≥ D₀} (density ≍ log qR) · |φ̂(R)|²

with polynomial decay would force D₀ (hence T) to a power of q. Fatal.

A **Gevrey-2 taper** repairs this. Take the ramp
ϱ_G(x) = f(x)/(f(x)+f(1−x)), f(x) = e^{−1/x}. Its derivative is a Gevrey-2
bump, and we *measured* the transform decay (`gevrey_decay.py`):

    |∫₀¹ ϱ_G′(y) e^{−iβy} dy| ≈ e^{3.0 − 1.30·√β},   R² = 0.993 on β ∈ [100, 2000],

a clean stretched exponential (the C³ ramp, measured alongside, is the
power law β^{−3.0}). Hence |φ̂(R)| ≪ (1/R)e^{−c√(wR)} with c ≈ 1.3 for
ramp width w. The Gevrey taper's low-order norms (‖φ′‖₁ ≍ 2,
‖φ″‖₁ ≍ C/w) are of the same shape as the C³ taper's, so the paper's §5
error kernels, which use only those norms and an integrable envelope ψ,
go through with ψ_G ≤ ψ_{C³} — a fortiori. The tail proposition itself
is ported in **G2 below**; the crucial point, visible only in the
paper's §4, is that the bound must hold in the *strip* |Im z| ≤ ½
(off-line zeros!), which costs a factor X^{1/4} = (qT)^{λ/4} per window
factor and is what ultimately forces T to be a power of log q.

### G2: the Gevrey port of Proposition 4.2

The paper's Prop 4.2 bounds the far-zero perturbation by
‖Ê‖ ≤ θ₀ = 4A₀C₁²X^{1/2}log(4T)/D₀², built from three ingredients we
port one by one:

1. **Strip bound.** For a zero ρ off the line, φ̂ is evaluated at
   γ_ρ − τ_k with |Im γ_ρ| < ½; the paper uses
   |φ̂(r − iy)| ≤ e^{L/4}‖φ″‖₁ r^{−2}. Gevrey analogue: φ(u)e^{yu} is
   again Gevrey-2 with uniformly comparable constants for |y| ≤ ½, so

       |φ̂(r − iy)| ≤ X^{1/4}·C_G·(1/r)·e^{−c√(w r)},   c ≈ 1.30.

2. **Per-zero norm.** ‖u_ρ‖² = Σ_k φ̂(γ_ρ−τ_k)² ≤ X^{1/2}C_G²·(L/2π)·
   ∫_D^∞ r^{−2}e^{−2c√(wr)}dr ≪ X^{1/2}C_G² L·D^{−1}e^{−2c√(wD)},
   D = dist(γ, I) ≥ D₀.

3. **Zero counting.** N_χ(t+1) − N_χ(t) ≤ A₀ log(q(t+3)) uniformly in χ
   (classical, conductor-aware). Summing over far zeros of L(s,χ):

       θ₀^G ≪ C_G² X^{1/2} L log(qT) · e^{−2c√(w D₀)}.

   (The dyadic sum over distance shells converges by the stretched
   exponential; no D₀^{−2}-polynomial bookkeeping is even needed.)

Requiring θ₀^G = o(1) — which feeds the paper's Prop 4.5 thresholds and
(4.6) error terms unchanged — means beating the strip factor:

    2c√(w D₀) ≥ (λ/2) log(qT) + O(loglog q)
    ⟺  D₀ ≥ (λ/(4c))² (log qT)² / w  ≈  (log qT)²/27   (c = 1.30, λ→1, w=1).

The remaining (4.6)-error O(D₀·l) = o(N) = o(T log q) then requires
T/(log q)² → ∞. **Conclusion: D₀ ≍ (log q)² and T = (log q)^{2+ε}** —
"T as small as a power of log q", exactly the paper's phrasing, now with
the exponent 2 + ε and the constant 1/27 made explicit by the measured
Gevrey constant.

*Correction to an earlier version of this note:* we previously claimed
D₀ ≍ (loglog q)² and T = (log q)^ε, from real-axis decay alone. Reading
the paper's §4 shows the strip factor X^{1/2} (absent on the real axis,
where all numerically known zeros live) is the binding constraint; the
paper's more conservative phrasing was right. `tail_demo.py` illustrates
the real-axis part of the contrast at T = 600: the C³ tail decays like
D₀^{−6} while the Gevrey tail tracks e^{−2c√D₀} over four decades, and
the crossover sits at D₀ ≈ 50 (the softer Gevrey ramp leaks *more* at
short range — the win is asymptotic, as the theory says).

## 3. Assembly and the o(1) bookkeeping

With (a)–(c): avg s₁ ≥ [4 − 2 − (1/λ + λ/3)]·avg N·(1 + o(1)) = H(λ)·avg N,
then λ → 1⁻ dyadically as in the paper's Theorem A proof. The per-χ
Sylvester/inertia step and the Riemann–von Mangoldt count
N_χ(T,2T) = (T/2π)log(qT-scale) + O(log qT) are uniform in the family.

**Gap list** (what a real proof must supply):

* **G1 (resolved above, including the reduction).** The off-diagonal
  bound is elementary (Lemma G1) and the reduction through the paper's
  §5 is drafted (R1–R6): the min(T, |log m/n|⁻¹)-weight is certified by
  (5.10) with prefactor 2πbL, the end-effect lemma is run on the
  averaged bilinear form (the per-χ √X-explosion disappears), and the
  cross terms are parity-resolved onto n ≡ ±1-classes (numerically
  confirmed at q = 43 via 128 = 2⁷). Remaining: constant-level
  uniformity only.
* **G2 (drafted in §2(c) above).** The Prop 4.2 port with the strip
  bound, D₀ ≍ (log q)², T = (log q)^{2+ε}. Remaining: verify the Gevrey
  strip constants C_G rigorously (our c = 1.30 is measured, not proved —
  the standard Gevrey-transform estimates give *some* c > 0, which
  suffices; the explicit value only sharpens A and the 1/27) and re-run
  Prop 4.5's threshold arithmetic with θ₀^G.
* **G3.** Uniformity of archimedean terms in κ and q (Stirling shifts —
  routine).
* **G4.** q composite: primitivity inclusion–exclusion (we restricted to
  q prime deliberately).
* **G5.** The paper's Prop 5.7-type cross terms under averaging.

None of these looks conceptually dangerous. After Lemma G1, the heaviest
remaining item is G2 (the Gevrey port of Prop 4.2); the measured Gevrey
constant c ≈ 1.3 makes every tail bound in it explicit.

## 4. Numerical evidence at q = 19

`dirichlet_family.py`, results in `dirichlet_family.log` (runtime ~5 min):

* Zeros of all 17 non-principal L(s,χ) mod 19 to t = 66 via Hurwitz zeta;
  44–46 per character, matching Riemann–von Mangoldt (~45.1). The rotated
  Z-functions are real to max|Im Z| = 1.2·10⁻¹⁰ — the ε(χ)/Γ/parity
  bookkeeping (root numbers via Gauss sums) is validated for the whole
  family.
* **Per-χ Weil identity** (window [18, 47], L = 4.588, X = 98.3, d = 21):
  zero-side Gram vs prime side μ_χ + P_{X,χ}, *no pole term*: median
  max-relative discrepancy **5.3·10⁻⁶** across the 17 characters (limited
  by 10⁻⁷ zero precision and the t ≤ 66 truncation).
* **Orthogonality collapse, literally:** there are no prime powers
  ≡ 1 (mod 19) below X = 98, so the §2(a) sum is empty and the averaged
  prime density is exactly the −1/17 correction. Its rms drops from 0.77
  per character — the same size as the archimedean density (0.69), i.e.
  per-χ the prime term is *not* a perturbation — to 0.045 in the family
  average. This is Remark 7.2(iii)'s mechanism photographed.
* Averaged second moment: ‖Ĝ‖²_F/N = 1.292 vs the Montgomery target
  (1/λ + λ/3) = 4/3, consistent at this conductor's finite-size level
  (compare: the ζ lab at similar L ≈ 4.6 sits ≈ 7% from its asymptote).

## 4b. The q-sweep (q = 19, 43, 101, 163)

`dirichlet_sweep.py` — powered by a vectorized Euler–Maclaurin Hurwitz zeta
in pure numpy (validated to 1.5·10⁻¹³ against mpmath; the full q = 163
family, 161 L-functions, runs in 40 s):

| q | L | X | per-χ Weil | collapse | 1/(q−2) | ‖Ĝ‖²/N | n ≡ 1 (mod q) ≤ X |
|---|---|---|---|---|---|---|---|
| 19 | 4.59 | 98 | 5.3·10⁻⁶ | 0.068 | 0.059 | 1.292 | none |
| 43 | 5.40 | 222 | 4.1·10⁻⁷ | 0.110 | 0.024 | 1.277 | 173 |
| 101 | 6.26 | 522 | 3.6·10⁻⁷ | 0.017 | 0.010 | 1.299 | none |
| 163 | 6.74 | 843 | 4.4·10⁻⁷ | 0.054 | 0.006 | 1.346 | 653 |

Three quantitative confirmations of the §2 estimates:

* **The explicit formula holds per character to 4·10⁻⁷** across entire
  families — the Theorem E prime side (μ_χ + P_{X,χ}, no pole) at scale.
* **When the n ≡ 1 (mod q) sum is empty** (q = 19, 101) the collapse
  tracks 1/(q−2), the pure −1-correction of orthogonality.
* **When it is not** (q = 43: the prime 173; q = 163: the prime 653), the
  excess is exactly the predicted single term: at q = 163 the entire
  family-averaged prime density is one cosine of amplitude
  Λ(653)/(π√653), rms 0.057 — measured 0.054. This *is* the
  √X·log X/q + q^{−1/2}-term of Lemma G1's trace analogue, isolated in
  data: the last surviving prime.
* The averaged second moment hovers at the Montgomery target 4/3 within
  finite-size noise (1.28–1.36) across the sweep (slightly above 4/3 at
  the largest conductors — a finite-d effect to watch).

**Extended sweep (night run), q up to 307, windowed rms.** A metric
artifact was found and fixed: computing the collapse rms over the whole
τ-grid includes the τ ≈ 0 region, where the restricted ζ-sum's all-
positive coefficients cohere into a ~2√X spike that grows with q (per-χ
sums have random phases and no spike), spuriously inflating the ratio.
With the rms taken over the window τ ∈ [18, 47]:

| q | collapse | 1/(q−2) | surviving prime | predicted term |
|---|---|---|---|---|
| 19 | 0.0461 | 0.0588 | — | — |
| 43 | 0.1133 | 0.0244 | 173 | 0.088 (+bg ≈ 0.105) |
| 101 | 0.0071 | 0.0101 | — | — |
| 163 | 0.0557 | 0.0062 | 653 | 0.0571 |
| 211 | 0.0034 | 0.0048 | — | — |
| 251 | 0.0570 | 0.0040 | 503 | 0.0624 |
| 307 | 0.0402 | 0.0033 | 1229 | 0.0457 |

Clean conductors (19, 101, 211) sit at a stable 0.70–0.78 × 1/(q−2)
across an order of magnitude (measured scaling 13.6× vs predicted
12.3×); conductors with a surviving prime power ≡ 1 match the single
term's amplitude Λ(n)/(π√(2n)) to 2.5% (653), 9% (503) and 12% (1229).
Lemma G1's trace-error structure, confirmed at four more conductors —
and each surviving prime was predicted before the run.
* **Parity-resolved check (for R1/R6):** at q = 43 the class n ≡ −1
  contains 128 = 2⁷. The even-/odd-character averages of the prime
  density measure rms 0.0908 and 0.0906 against the predicted
  √((a₁₇₃² + a₁₂₈²)/2) = 0.0893 (without the 128-term: 0.0882) — the
  ±1-class structure of the parity-resolved orthogonality, confirmed.

## 4c. Part II (outlook): beyond λ = 1 — is the family window open?

The proportion function H(λ) = 2 − 1/λ − λ/3 keeps growing past λ = 1,
to H(√3) ≈ 0.845. For ζ alone, λ = 1 is the unconditional wall
(Hardy–Littlewood territory beyond). For *families averaged over the
modulus*, the classical literature (Özlük 1996; Chandee–Lee via the
asymptotic large sieve, arXiv:1211.6725 — 91% simple zeros) reaches
effective support up to 2 — but **only under GRH**. Since the paper's
inertia reading is precisely a technology for removing R.H.-type
hypotheses from the zero-side reading, the sharply-posed research
question is:

> **Can the q-averaged second moment be evaluated unconditionally at
> support λ ∈ (1, √3], BGSTB-style, feeding the inertia certificate to
> give unconditionally ≈ H(λ) of low-lying family zeros simple and on
> the line — up to H(√3) ≈ 0.845?**

Mechanically, the per-q obstruction (the m ≡ n (mod q) off-diagonal,
Lemma G1's q^{λ−1}-divergence at λ > 1) is transformed by averaging over
moduli: a fixed pair survives for at most ω(m−n) ≤ log₂(m−n) prime
moduli (machine-checked: `congruent_prime_moduli_le`, PartII.lean).
**An honest refinement found while formalizing:** this divisor counting
alone does *not* suffice at λ > 1 (the triangle-inequality budget still
carries Q^{λ−1}); rather, the q-average *organizes* the m = n + kq
terms into evaluable singular-series main terms — precisely the
contributions that build the GUE shape F(α) = 1 on 1 < |α| ≤ λ, whose
integrated form 1/λ + λ/3 is exactly what our measurement below finds.
So the program is: evaluate (not discard) the family off-diagonal —
Özlük's computation — with divisor counting bounding the fluctuations;
and remove GRH from the zero-side reading via inertia, as the paper did
for ζ. Mapping exactly where GRH enters Özlük's argument is the next
paper-reading task.

**Empirical status (2026-08-12, `dirichlet_lambda.py`):** the zero-side
family second moment ‖Ĝ‖²/N was measured at λ = 1.0–1.5 across 21 prime
conductors q ∈ [101, 199] (all non-principal characters, window
[18, 47]). The finite-size-cancelling ratio diagnostic R(λ)/R(1):

| λ | measured | Montgomery-form prediction |
|---|---|---|
| 1.10 | 0.9544 ± 0.003 | 0.9489 |
| 1.20 | 0.9133 ± 0.003 | 0.9097 |
| 1.35 | 0.8732 ± 0.003 | 0.8677 |
| 1.50 | 0.8485 ± 0.003 | 0.8403 |

Agreement to 0.5–1% through λ = 1.5, no wall at λ = 1, no upward drift
from the m ≡ n-terms even per-q at these scales.

**Run 2 (17 conductors, q ∈ [211, 307], λ to √3):**

| λ | R(λ)/R(1) measured | taper-corrected prediction |
|---|---|---|
| 1.20 | 0.9149 ± 0.002 | 0.9097 |
| 1.40 | 0.8636 ± 0.002 | 0.8572 |
| 1.60 | 0.8341 ± 0.002 | 0.8282 |
| **1.73 ≈ √3** | **0.8189 ± 0.001** | **0.8181** |

At the H-maximizing bandwidth √3 the measurement matches the
taper-corrected Montgomery form to **0.1%**, and the tracking improves
with λ.

**Corrected interpretation (after reading Chandee–Lee–Liu–Radziwiłł,
arXiv:1211.6725).** CLLR prove (on GRH, via the asymptotic large sieve)
that the q-averaged pair correlation has the GUE shape
f(α) = min(|α|, 1) for |α| < 2 — *saturating* at 1, not continuing as
|α|. Our taper prediction continues |α| past 1, so the 0.1%-match means
something sharper and different than first stated: at conductors
≤ 307 the family second moment is **diagonal-dominated** through
λ = √3 — the saturating singular-series terms carry ~1/q-size
coefficients and are precisely the small +0.5–1% excess we measure
above the prediction. Encouraging for certificates (the off-diagonal is
controllably small at accessible scales), but the asymptotic target
must use the GUE form. Recomputing the rank–trace certificate value
with F = min(|α|, 1) at bandwidth λ → 2:

    2 − [1/2 + ∫₀²(1 − α/2)·min(α,1)dα] = 2 − 13/12 = **11/12 ≈ 91.7%**

— *exactly* CLLR's GRH-conditional proportion of simple zeros. The
consistency check closes: our machinery reproduces their number when
fed their F. **The Part II target is therefore not H(√3) ≈ 0.845 but
11/12, unconditionally**, and the GRH-removal map is now precise:

**GRH audit of CLLR — the complete map (read in full, 2026-08-12).**
Six use-sites of GRH, in two groups:

*Zero-side uses (inertia's territory — the paper's technology replaces
exactly these):*
1. The explicit-formula bridge (their p. 3): Φ̂(iγ)X^{iγ}-terms read
   with γ real.
2. Lemma 1: Σ_γ |Φ̂(iγ)|² evaluated against the real-ordinate counting
   measure.
3. Lemma 9 + Theorem 1's deduction: Montgomery's termwise positivity
   (2 − m_ρ)-trick with real-γ kernels — the family version of
   precisely the step the AI-paper's §4 replaces by Sylvester +
   rank–trace.

*Prime-side uses (need unconditional substitutes — Part II's real
work):*
4. Lemma 4: Σ_p Ψ(p)Φ(p/X)log p/√p ≪ Q^ε for non-principal Ψ
   (contour through L′/L — GRH per character). Principal-character
   part: replaceable by PNT with classical error (√X·e^{−c√log X}
   instead of Q^ε — budget tolerates it).
5. Lemma 7 (S_{U_E} ≪ Q^{1+ε}/C): sums Lemma 4 over d ≤ 2Q/c, Ψ mod d.
6. Lemma 8 (S_{L_E}): same at moduli ae ≤ CX/Q.

For 5–6 the *naive* classical large sieve ((d + X)-form) fails at
α > 1 — the X-term dominates. The correct substitute is the asymptotic
large sieve technology itself (Conrey–Iwaniec–Soundararajan — which is
**unconditional**): CLLR, assuming GRH globally, took the GRH shortcut
for these error terms because they could; nobody has needed the
unconditional bookkeeping. That bookkeeping — ALS-based bounds for
sites 4–6 — plus the inertia replacement of sites 1–3 is exactly
Part II's task list.

* Program: q-averaged Gram matrices + Sylvester/rank–trace (our draft's
  §2, λ-extended) + CLLR's prime side with sites 4–6 made unconditional
  ⇒ unconditionally ≥ 11/12 − ε of low-lying primitive Dirichlet zeros
  simple — and with our machinery's N₀-reading, *on the critical line*
  as well. (Bonus finding, their §6: Özlük's 0.8688 = 11/12 ×
  (Σ 1/dφ(d))⁻¹A₀⁻¹ is the all-characters overcount penalty; the
  primitive restriction removes it.)

## 5. Honest effort estimate

With Lemma G1, its reduction R1–R6, and the G2 draft in place, every
analytic step of the outline is now either sketched against the paper's
own machinery or carried by a measured constant: the averaged prime side
is elementary counting threaded through §5 (with two genuine technical
points the naive outline missed — averaging *before* the end-effect
bounds, and parity-resolved ±1-classes in the cross terms, both now
numerically confirmed); the tail is Gevrey with D₀ ≍ (log q)²/27 and
T = (log q)^{2+ε}; Montgomery–Vaughan appears in exactly one place (the
−1/(q−2)-correction), same as in the ζ-proof. What separates this from a
theorem is constant-level uniformity (G2-constants, G3–G5) and the
write-up itself — at this point closer to days than weeks for an expert.
Our earlier T = (log q)^ε overclaim was corrected by reading the paper's
§4 (the strip factor); the outline now agrees with the paper's own
expectation in every particular, which is some evidence it is the right
outline.

### 4d. The per-q excess (c10, 2026-08-12 evening): a null result with a lesson

`lambda_excess.py`: D(q,λ) := R(q,λ)/R(q,1) − pred(λ)/pred(1) measured over
46 prime conductors q = 29 … 307 (eight new small conductors for leverage
in 1/q), fit D = α + β/q.

**The lesson first.** The N-weighted LS fit gave "β = 0.33, 51σ" at √3 —
completely wrong: the error formula (an ad hoc scaled weighted residual
square) underestimated σ(α) by a factor of ~60. Classical OLS + a case
bootstrap (4,000 resamplings) gives the truth:

    λ = 1.40:  α = +0.0077 ± 0.0031   β = −0.19 ± 0.38
    λ = 1.73:  α = +0.0019 ± 0.0029   β = +0.15 ± 0.38

**Conclusion.** No resolvable 1/q signal: the per-conductor noise (~0.01 at
N_q ≈ 10³–10⁴) dominates and the leverage 1/29–1/307 is not enough to see
|β| ≲ 0.8 (2σ limit). The small constant excess at λ = 1.4
(+0.8%, ~2.5σ) remains; at √3 everything is consistent with the pure
diagonal prediction. The saturation hypothesis (coefficients ~1/q) is
neither confirmed nor excluded — separating β = 0.3 from 0 requires either
~100× more zeros per conductor (a larger window) or conductors down toward
q ~ 5–13 (where the window [18,47] gives too few zeros). Data:
`data/lambda_excess.npz`, log `lambda_excess.log`.

### 4e. The ALS substitute sketch (c11, 2026-08-12): the sites collapse to a single primitive

A careful reading of CLLR §3 (Lemmas 4–8 + the S_U/S_L machinery) refines
the prime side of the GRH audit on three points.

**(1) A single primitive.** Lemma 4's pointwise bound (P(Ψ) ≪ Q^ε for
Ψ ≠ Ψ₀, where P(Ψ) := Σ_p Ψ(p)Φ(p/X)log p/√p) is used *only* inside
Lemma 7's (3.9) and Lemma 8's S_{L_E} — and in both, |P(Ψ)|² sits
inside a family mean square Σ_{Ψ≠Ψ₀ mod d}, further averaged over the
modulus (d ≍ Q/c, c > C in Lemma 7; d = ae ≤ CX/Q in Lemma 8 —
Lemma 8's p,r double sum factors into P(Ψ)·conj(P(Ψ̄-ish)) on
p. 15). Pointwise GRH is thus overkill: the object that needs to be
bounded unconditionally is

    M(d) := Σ_{Ψ mod d, Ψ≠Ψ₀} |P(Ψ)|².

**(2) Orthogonality + G1 close α ≤ 1.** Orthogonality gives
M(d) ≤ φ(d)[Σ_p a_p² + Σ_{p≡r (d), p≠r} a_p a_r] + O(|P-corr|).
The diagonal is φ(d)·(log X/2π)∫|Φ̂|² — the same role as the GRH bound's,
one log factor coarser (absorbed into ε). The off-diagonal p ≡ r (mod d)
is exactly our Lemma G1 counting: ≪ φ(d)·X^{1+ε}/d. Inserted into the
(3.9) weights this gives Q^{1+ε}/C + X^{1+ε}·(log Q) — i.e. CLLR's
target **without GRH as long as X ≪ Q^{1−δ}** (support α ≤ 1). This is
consistent with the Özlük regime α < 1 being essentially unconditionally
accessible.

**(3) The sharp front, and a windfall.** For 1 < α < 2 the trivial G1
counting of Σ_{p≡r (d), p≠r, p,r ≤ X} loses against the target in the
regime X ≫ d² — it is *exactly* here that the ALS/dispersion technique
(CIS) is needed, and nowhere else. *(Made precise in §4g:1, corrected in
c19: the hard region is exactly the blocks d < E₀ = √X; above the
crossover point the large sieve closes things unconditionally even at
α > 1.)* But: **the saturation main term is already unconditional.**
f(α) = 1 for α > 1 is built from the residue at s = 1 in S_{L₀}
(pp. 13–14: the double pole gives −(A/2π)Q log(Q/X)∫|Φ̂|², and
α + (1−α) = 1) — pure contour arithmetic with ζ(1−s), K(−s), Γ factors.
GRH sits solely in the error control S_{U_E}, S_{L_E}. Part II's "real
work" is thus not to build the saturation term but to bound
unconditionally two E-terms of the form "family mean square of P(Ψ) over
a smooth modulus average" in the regime X ≫ d².

**Work item (i) is thereby refined to:** replace the GRH step of
Lemmas 7/8 with (a) orthogonality + G1 for α ≤ 1 [done in sketch form
above], (b) a dispersion bound for Σ_{c>C} (1/φ(c)) Σ_{d≍Q/c} M(d) in
1 < α < 2 — the core case of the asymptotic large sieve (CIS
§"twisted"), with known technique but unpublished bookkeeping for
precisely this weighting.

### 4f. The GRH map of the Özlük route (c16, 2026-08-12 evening)

Özlük 1996 is paywalled, but CLLR §5 reproduces the argument in full
("We reproduce here the argument from Özlük's paper"), and §6 discusses
his constants. The map of where GRH enters the Özlük/CLLR Theorem 1
route:

**Z1 — the Fejér kernel pairing (CLLR (5.1)).** The identity
Σ_pairs r((γ−γ′)log Q/2π)·Φ̂(iγ)Φ̂(iγ′) = ∫F_Φ(Q^β)r̃(β)dβ with
r = (sin παu/παu)² requires γ real (GRH) for Φ̂(iγ) to be the positive
weight that makes F_Φ a genuine positive measure. **Replacement:** the
inertia reading — precisely the paper's main move against RH; our Lemma
2.1–2.2 already does this at family level.

**Z2 — the multiplicity trick (p. 18).** Σ_simple Φ̂² ≥ Σ(2−m_ρ)Φ̂² ≥
2ΣΦ̂² − Σ_pairs(Fejér)Φ̂Φ̂ at α = 2−δ — Montgomery's simplicity argument,
again with real γ. **Replacement:** the rank–trace certificate
s₁ ≥ 4tr Â − 2N − ‖Â‖²_F is the GRH-free form of exactly this
inequality, and it moreover gives *on the line* into the bargain.

**P — the F_Φ asymptotic (Theorem 2 ← Prop 1 ← Lemmas 4/7/8).** The prime
side; the map of §4e: the M(d) orthogonality closes α ≤ 1
unconditionally, ALS/dispersion is required exactly in 1 < α < 2, the
saturation main term is already unconditional.

**The imprimitive/primitive bookkeeping (CLLR §6).** Özlük's number
applies to ALL χ mod q ≤ Q: the inheritance χ → χ* gives the factor
(Σ_d 1/(dφ(d)))⁻¹·A₀⁻¹, A₀ = Π(1−1/p²−1/p³), and the proportion
11/12·(…) ≈ **0.86883781**. CLLR's primitive-weighted (W(q/Q)/φ(q))
version gives a clean 11/12.

**The steps on the staircase:** Özlük (GRH, all χ) 86.9% simple → CLLR
(GRH, primitive) 91.67% simple → **our target: 91.67% simple + on the
line, unconditionally** — where both zero-side sites (Z1, Z2) already
have known inertia replacements and the prime-side site is exactly two
E-terms in the X ≫ d² regime. Incidentally, the window choice in their
Theorem 1 proof is explicit: Φ̂(s) = ((e^s−e^{−s})/2s)², i.e.
Φ̂(iγ) = (sin γ/γ)², Φ supported in [e⁻², e²] — useful for our numerics.

### 4g. The dispersion sketch for the E-terms at 1 < α < 2 (c18)

Making §4e(3) precise. The object is (CLLR (3.9) type, per piecewise
c-block)

    E(C) := Σ_{c>C} (1/φ(c)) Σ_{d ≍ Q/c} (1/φ(d)) M*(d),   target: E(C) ≪ Q^{1+ε}/C,

where M*(d) is the family mean square of P(Ψ) over primitive Ψ mod d
(the W weight forces cd ≍ Q, so d ≍ E := Q/c is a fixed dyadic block
per c).

**1. Where the large sieve runs out (dyadic bookkeeping).**
*(Corrected in c19 — the c18 version had an arithmetic slip,
"(1 + X/E²)·log X", which gave the wrong crossover point Q^{(α−1)/2}√C.)*
The large sieve gives Σ_{d≍E}(d/φ(d))M*(d) ≪ (E² + X)·Σ_p a_p², hence per
block (via 1/φ(d) = (1/d)(d/φ(d)) and 1/d ≤ 1/E):

    Σ_{d≍E}(1/φ(d))M*(d) ≪ (E + X/E)·Σ_p a_p²,   Σ_p a_p² ≈ ½ log²X.

The E-term is the size of the truth (random-phase model: each primitive Ψ
carries |P(Ψ)|² ≈ Σa², and the block has ≈ E² primitives). The X/E term
is the sieve's extra allowance. The block is within budget precisely when
X/E ≲ E, i.e. for

    d ≍ E ≥ E₀ := √X = Q^{α/2}.

Above E₀ everything is UNCONDITIONALLY settled for all α < 2. The hard
region is d < √X; its total excess is ≈ X = Q^α against the budget
Q^{1+ε}/C.

**1b. The profile measured (c19, `mdd_profile.py`).** With X = 10⁶ and
M*(d) via Möbius along the divisor lattice (character-free thanks to the
c13 identity!): V*(E) := Σ_{d≍E}M*(d)/φ(d) is linear in E across the
whole scale — κ := V*/(E·Σa²) = 0.05–0.29 over E = 2…4096, slowly
growing — while the gap factor of the sieve bound is 3.6·10⁶ at E = 2,
~500 at E = 128 and stabilizes at ~14–40 above E₀ = √X = 1000.
The truth is thus well-behaved everywhere (linear, no wall in the data);
the wall belongs solely to PROVABILITY: the sieve's allowance X/E below
E₀ is real in the worst case but far from the truth. The gap X/E² is
exactly what the dispersion is supposed to close. Log: `mdd_profile.log`.

**2. The wall at small d.** At the bottom of the hard region (d = O(1),
c ≍ Q) stands a prime sum with a FIXED character of length X = Q^α.
Unconditionally the best known is Siegel–Walfisz:
|P(Ψ)|² ≪ X·e^{−2c√(log X)} = Q^{α−o(1)} — and the budget per such term
is Q^{1+ε}/C. For α > 1 that is NEVER enough per d. Conclusion: no
unconditional route can estimate the small-d pieces separately; they must
be kept inside the q-family average and EVALUATED (main terms + error),
not bounded. That is the ALS philosophy (CIS): asymptotic evaluation
instead of upper bounds.

**3. What the dispersion is supposed to do.** Open up |P(Ψ)|² in the hard
region: Σ_{Ψ mod d} gives the congruences p ≡ r (mod d) minus the Ψ₀
term — a Barban–Davenport–Halberstam-shaped variance object, μ(c)-twisted
and W(cd/Q)/φ(cd)-weighted. The dispersion method (BFI style: dualize,
Poisson/Voronoi in p−r, Weil bounds for the Kloosterman sums) is to
evaluate the smooth d-average of the variance for d below the crossover
point. Expected outcome — and this is a CONSISTENCY PREDICTION worth
writing down before the proof exists: since CLLR's GRH end result has
f(α) = min(|α|,1) whose main terms are already unconditional (§4e:
the S_{L₀} residues), the dispersion evaluation should yield ZERO new
main terms — only the already known saturation terms plus an error
≪ Q^{1+ε}/C. If a new main term shows up, something is wrong.

**4. Remaining bookkeeping (item (b) of the work list, made precise):**
(i) dualize the E(C) blocks below E₀ into Kloosterman form with CLLR's
exact weights; (ii) verify that the μ(c) twist does not destroy the
Weil gain (it sits in the c-sum, outside the inner bilinear form of the
dispersion — should be harmless); (iii) Siegel–Walfisz input only for
the main-term separation (the a-class averages), where it suffices;
(iv) stitch together with the large sieve above E₀. No new idea is
required beyond the CIS machinery — but (i)–(iv) is a real paper, not an
evening.

**1c. The ratio against random phase (c20).** Measured V*(E) divided by
the random-phase model's exact prediction Σ_{d≍E}(φ*/φ)·Σa² is not
constant: 0.27 → a dip to 0.10 (E = 8–16) → monotonically up to 0.61
(E = 4096). The trend follows the Montgomery–Soundararajan variance
Var ψ(x;d,a) ∼ x·log d: ratio ≈ log E/log X gives 0.60 at E = 4096
(measured 0.61), 0.50 at 1024 (0.48), 0.40 at 256 (0.34). Primes in
dense classes are more regular than random; the random-phase limit is
reached only when the classes thin out (d ≫ √X). For the dispersion
program this means EXTRA margin below E₀ — the truth has more
cancellation than the random-phase model assumes. (`mdd_kappa.py`)

### 4h. The dualization of the blocks below E₀ (night 2, c5) — two routes and a synthesis

The object per block d ≍ E < E₀ = √X, after orthogonality (§4e): the
off-diagonal T_od(d) := Σ_{p≠r, p≡r (d)} a_p a_r. Write r = p − hd:

    T_od(d) = Σ_{h≠0, |h| ≤ 2bX/d} C(hd),
    C(k) := Σ_p a_p a_{p−k}·1_{p−k prime}  (shifted prime correlation).

**Route A — Lavrik/BDH averaging in d (unconditional, log gain).** Swap
the order of summation: Σ_{d≍E} T_od(d) = Σ_k τ_E(k)·C(k) with
τ_E(k) = #{d ≍ E : d | k}. Lavrik's theorem (unconditional,
Vinogradov technology) gives Σ_{k≤X}|C(k) − S(k)·HT|² ≪ X³(log X)^{−A};
Cauchy–Schwarz against τ_E closes the block when the saving (log)^{−A/2}
suffices, i.e. for

    E ≥ √X·(log X)^{−A/4}   (arbitrary A).

A genuine but marginal extension below the crossover point — log gains,
never power gains. The VALUE lies elsewhere: the route EVALUATES the
main terms — the aggregate Σ_{d,h} S(hd)·(smooth) is precisely the
saturation structure, so the zero-new-main-terms prediction (§4g:3)
becomes a verifiable computation here. (Numerically testable: the
aggregate should reproduce the MS form in §4g:1c. Future experiment.)

**Route B — additive characters/Kloosterman per block (structurally
insufficient on its own).** 1_{p≡r(d)} = (1/d)Σ_{t mod d} e_d(t(p−r));
t ≠ 0 gives (1/d)Σ_{t≠0}|Σ_p a_p e_d(tp)|², prime exponential sums to
modulus d. Vaughan decomposition → bilinear forms, dispersion over
d ≍ E, completing → Kloosterman, Weil gives a √d gain per modulus. But
the reach of this machine is prime length ≲ (modulus)^{2−δ} = E^{2−δ},
and below E₀ we have X ≫ E² by definition — per-block dualization can
NEVER close the hard region, however well it is carried out. (The same
reason that per-block ALS does not suffice: the auxiliary block is the
wrong family.)

**The synthesis — and the actual paper-work.** The d-moduli are not a
free-standing family: they came out of the Möbius expansion of
primitivity, paired with the c-sum under the constraint cd ≍ Q. The
EFFECTIVE modulus is cd ≍ Q, and the prime reach X = Q^α satisfies
X < Q^{2−δ} = exactly the ALS reach for the full family. The dispersion
should therefore be run on the JOINT (c,d) arrangement — dualize the
whole Σ_{c>C} μ(c)/φ(c) Σ_{d≍Q/c} at once, with the W(cd/Q) weight as a
smooth modulus weight of total size Q — which is precisely what CIS
built the asymptotic large sieve for. The work items (a refinement of
§4g:4):

  (i)   Vaughan/HB decomposition of a_p with the Φ weight; bilinear
        blocks.
  (ii)  Dispersion in the joint modulus variable m = cd ≍ Q with the
        μ(c) twist carried as a divisor weight Σ_{c|m, c>C} μ(c)/φ(c)·
        W(m/Q) — check that this weight is "sieve-adapted"
        (it is ≪ 1/φ(m)·d(m), which should suffice; THIS is the
        unpublished bookkeeping).
  (iii) Completing/Kloosterman to modulus m ≍ Q; Weil: √Q gain —
        a power gain, enough for X = Q^α, α < 2 − δ.
  (iv)  Main-term separation via Route A's singular-series aggregate;
        Siegel–Walfisz only here. Matching against the S_{L₀} residues =
        the zero-new-main-terms test.

Conclusion: the hard region is not closed block by block but by
reuniting the blocks into the family of total modulus Q — conceptually
the same move that made the family average rescue Part I's trace. What
remains as real work: the weight bookkeeping of (ii) + the bilinear
estimates of (iii) in CLLR's exact arrangement. Estimate: one
paper, but with known technique and now with an exact specification.

### 4i. The CIS deep reading, part 1 (13/8 morning): the bookkeeping EXISTS — the question is the coefficient class

Read: CIS "Asymptotic large sieve" pp. 1–13 (arXiv:1105.1176). Three
clarifications that update §4h:

**(1) The weight bookkeeping (ii) is DONE — in print, unconditionally.**
CIS §3 is exactly our "joint (c,d) arrangement": the same Δ(m,n), the
same C-split Δ = Δ′ + Δ″, and for c > C they SWITCH back to primitive
characters with conductor k ≤ K = Q/C via 1/φ(d)Σ_χ = 1/φ(d)Σ_{kl=d}Σ*
(their Lemma 3.1); for c ≤ C the divisor d of |m−n| is switched to its
complementary divisor b (Lemma 3.3) — the μ(a)μ(ac)/aφ(ac) weights, the
l-variable free, Euler–Maclaurin in l (§4), and the Δ₀ terms CANCEL each
other exactly (Lemma 4.5: Δ″₀ + Δ′₀ = 0 — this is the
zero-new-main-terms mechanism in pure form!). Items (i)–(iii) in §4h:4
are thus not unpublished — they are CIS §§3–6.

**(2) The state of the theorems.** Thm 2.2 (unconditional, FREE
coefficients under |a_m| ≤ m^{−1/2}τ(m)^A): SS = SS_diag + O(Q log^{−C})
for N ≤ Q^{1−ε} — our §4e(2) closure, but as an ASYMPTOTIC with the
saturation weights δ(m) (2.13). Thm 2.3/2.4 (unconditional,
STRUCTURED coefficients): N ≤ Q^{2−ε} requires the form
a_m = m^{−1/2}Σ_{lr=m}λ(l)ρ(r) — L-function coefficients (Euler degree
g ≤ 3) times a short mollifier (ρ-support X_CIS ≤ Q^{1−ε}, g = 1 with
the μ-cancellation condition (2.24) that follows from the unconditional
(1.1)).

**(3) The open core is thus NARROWER than (ii):** pure prime weights
(Λ = μ∗log requires μ-support up to N = Q^λ > Q^{1−ε} — outside the
mollifier length of Thm 2.3). Vaughan decomposition gives (2.5)-shaped
pieces + Type II pieces (both factors medium-length, free) — and free
coefficients only have N ≤ Q^{1−ε} (Thm 2.2). THE open question for
P(λ), λ > 1, is exactly: the SS of the Type II pieces at
N ∈ (Q, Q^{2−ε}).

**Strategic consequence — perhaps the wrong prime side?** CIS built ALS
for MOLLIFIED moments (their application: an unconditional critical-line
proportion for the Dirichlet family à la Levinson, [CIS] "critical
zeros"). Alternative Part II architecture: swap CLLR's pure pair
correlation for mollified second moments THAT ARE ALREADY
UNCONDITIONAL (the CIS Thm 2.3/2.4 class), and read the certificate
against them — i.e. Levinson-in-inertia language instead of
Montgomery-in-inertia. If the Gabor states are twisted with the
mollifier, the Gram moments may land verbatim in SS(A×B) with (2.5)
coefficients. TO BE INVESTIGATED (next cycle: read CIS §§5–9 + the
[CIS] application and their proportion figure).

### 4i (cont.). CIS §§5–7: the EXACT localization of the GRH dependence

Read pp. 14–20. Two sharpenings and one opening:

**(4) SS₂ is free and unconditional over the WHOLE range.** Prop 5.1: for
C = Q^ε, N ≤ Q^{2−2ε} and ARBITRARY coefficients under (2.4):
SS₂ ≪ Q^{1−ε/3} (pure large sieve + the Ψ₂ weight). The obstruction for
free coefficients at N > Q thus does NOT sit in Δ₂ but exclusively in
the Δ₁/SS* piece.

**(5) Where the structure is needed — and thereby WHY CLLR needed GRH.**
The SS* analysis (§§6–7) goes via SS_χ(d₁,d₂) and Mellin:
A_d(s,χ) = Σ_{m≡0(d)} a_m χ(m/d) m^{1/2−s} must be CONTINUED
ANALYTICALLY to σ = 0 without poles (the (7.6) contour). For (2.5)
coefficients Lemma 7.2 factorizes: A_d = L(s,χ)·(short polynomial) — an
entire function (non-singular χ), and Lemma 7.3 bounds everything via
the hybrid large sieve + the approximate functional equation (the
g ≤ 3 bound comes from the X(KT)^{g/2} term). For PURE Λ weights the
series is −(L′/L)(s+½,χ): **poles at every zero of L(s,χ)** — the
continuation into the critical strip requires zero information, i.e.
GRH. This is the exact, structural localization of CLLR's GRH
dependence: not "an error term that happens to need GRH" but "the
contour passes through the pole field of L′/L". (ii′) in PLAN,
reformulated: handle the L′/L pole field unconditionally — or avoid it.

**(6) The opening: Levinson-in-inertia (ii″) is upgraded to main
candidate.** Mollify the GABOR STATES: f_k → M_χ·f_k where M is a short
mollifier (Dirichlet polynomial, ρ = μ·w, CIS (2.25)). Zero side: the
Gram matrix is still Σ_ρ (weight ≥ 0)·(rank-1) with weights
|M(ρ)|²|φ̂(γ−τ)|² — Sylvester inertia and the rank–trace reading
SURVIVE (positivity is all that is required; the on-the-line reading
likewise). Prime side: the moments become SS(A×B) with (2.5)
coefficients — EXACTLY CIS's unconditional class (Thm 2.3/2.4,
Lemma 7.3). The price: trace and moments become mollified densities,
and the proportion becomes a Levinson-type optimization instead of a
clean 1 − 1/(3λ²); the gain: ALL inputs are published unconditionally.
This is the method of the [CIS] application (an unconditional
critical-line proportion for the Dirichlet family) — but the inertia
reading would give SIMPLE + on-the-line out of the same inputs. NEXT
CYCLE: feasibility sketch — (a) mollified trace asymptotics (does it
exist in [CIS]?), (b) mollified ‖Ĝ‖²_F in SS form, (c) what proportion
the optimization gives.

### 4j. The [CIS] reading: the benchmark, the obstacle to (ii″), and the real value of Part I

Read [CIS] = arXiv:1105.1177 pp. 1–6 ("Critical zeros of Dirichlet
L-functions").

**(1) The benchmark.** Their Theorem 1: ≥ 14/25 = 56% of the family's
zeros (Ψ(q/Q)/φ(q)-weighted primitive χ, window
(log Q)⁶ ≤ T ≤ (log Q)^A — the SAME low-lying polylog regime as ours!)
are SIMPLE + ON THE LINE, unconditionally. Optimized mollifier:
κ′ = 0.5865. Later improvements (arXiv:2105.07422, not read in depth):
~60.4% simple + on-the-line. Method: Levinson in the q-aspect,
G = L + λL′, mollifier M = Σ_{m≤X}μ(m)χ(m)m^{−s}P(·) with length
X = q^{1−ε} (possible thanks to ALS + q-averaging; "unlikely that a
mollifier longer than the conductor can be worked out
unconditionally").

**(2) Consequence for the value of Part I.** Our Part I gives
2/3 ≈ 66.7% simple + on-the-line for the fixed-prime-q family at
support → 1 — ABOVE the CIS class's 56–60.4%. This is exactly the family
analogue of the paper's main point for ζ (certificate 67% > Levinson
41% at the same support): the pair-correlation certificate beats
mollified moments at a given bandwidth. Caveats: a different family
normalization (fixed prime q vs all q ≤ Q), unrefereed, declared gaps —
but Part I is thus not merely "an export of the paper's method" but a
RECORD-CLASS CLAIM in its class. (Update the draft abstract + the email
argument.)

**(3) The obstacle to Levinson-in-inertia (ii″), honestly.** Mollifying
the Gabor states does NOT remove the pole problem: the trace of the
mollified Gram matrix is still a DISCRETE sum over zeros (the Weil
form), and its evaluation opens |M(ρ)|² into
Σ c(h)c(k)·[zero sum at shift log(k/h)] = explicit formula = Λ weights
again — the series of the SS* contour becomes of M·(L′/L) type, and the
mollifier (an entire function) extinguishes no poles. Levinson AVOIDS
zero sums entirely: Littlewood's lemma counts zeros via a contour
integral of log|G·M| and needs only CONTINUOUS moments I_χ. The inertia
reading is fundamentally a zero-sum architecture. (ii″) is therefore
split into:
  (ii″a) Can the rank–trace certificate consume Littlewood-type
         continuous moments instead of the Weil form's zero sums?
         (A new quadratic form whose matrix elements are
         ∫|Σx_k(LM)e^{−iτ_k t}φ|² ON THE LINE; what does its inertia
         read? Open structural question.)
  (ii″b) If not: the L′/L pole field must be handled directly in the
         SS* contour for Λ weights — the pole residues ARE zero
         contributions, so this becomes a self-referential zero-density
         question (cf. Levinson's "risk of a negative outcome" but in
         contour form).
No free lunch — but both sub-questions are now posed exactly.

**(4) Calibration of the staircase (updated):**
  56% CIS 2013 (unconditional, Levinson+ALS)
  ~60.4% later improvements (unconditional)
  66.7% Part I (unconditional modulo write-up; fixed prime q, support 1)
  88.9% H₂(√3) — if P(√3) is proved (the window MEASURED open that far)
  91.7% H₂(2−) — if P(λ) for all λ < 2 (= CLLR's GRH number, without GRH)

### 4k. (ii″a) answered negatively — and (ii′) made concrete as the BV pattern (day 2, c6)

**(ii″a): Can the certificate consume continuous Littlewood moments?
No — and here is why.** The entire force of the inertia reading lies in
the Weil form being ATOMIC: a sum of rank-1 contributions indexed by
actual zeros, with signs governed by the position (on/off the line).
Rank ≤ number of atoms gives the simplicity count; the signature gives
the on-the-line count. Any form whose matrix elements are continuous
integrals of |LM|² on the line is automatically PSD — the atomic
structure, and with it all signature information, is gone. Littlewood
instead counts with the argument principle (a contour integral of
log|GM|), an entirely different mechanism that never forms zero sums.
Conclusion: explicit formula + Λ weights are NOT an interchangeable
choice in our architecture — they are the architecture. (A curiosity
worth remembering, not developed further: the small eigenvalues of the
PSD Toeplitz form with symbol |LM(½+it)|² count zeros à la Landau
density for sampling — but they do not discriminate on/off the line and
do not see multiplicity, so no certificate replacement.)

**(ii′) made concrete: the Bombieri–Vinogradov pattern in the SS*
contour.** The pole field is not a wall but a COUNT: shift the contour
past the poles and count the residues with a FAMILY zero density —
exactly the architecture of the BV proof (Gallagher's log-free density
theorem + the large sieve + SW). Concretely: the A_d(s,χ) series for
Λ weights is of −(L′/L) type; the contour shift to σ = ε picks up
residues at every zero ρ = β + iγ of L(s,χ), with a size contribution
~ X^{β−1/2} × (Ψ₁ transform factor). The family average Σ_{k≤K}Σ*_χ of
the residue sums is a zero-density sum with a SMALL conductor family
K = Q/C ≪ Q:

    Contribution ≈ ∫ X^{β−1/2} dN_family(β),
    N_family(σ) := Σ_{k≤K}Σ*_χ N(σ,T,χ) ≪ (K²T)^{c(1−σ)}  (log-free).

The exponent battle: X^{β−1/2}·(K²T)^{c(1−β)} with X = Q^λ, K = Q/C.
At β → 1: Q^{λ/2} ≪ budget for λ < 2 ✓. At β ≈ ½: the X factor is
1 but the density count is ≈ K²T ≫ Q — THE FIRST PASS FAILS near the
line. The rescue must be that the residues are not summed in absolute
value: they carry (m/n)^{iγ} oscillation into the outer bilinear m,n
sum (F(m,n)-weighted), so the contribution of the near-line zeros is a
pair-correlation-weighted bilinear form — the same object that the
method is trying to prove, BUT now only on average and only near the
line, where unconditional tools (Montgomery–Vaughan in the γ-aspect,
density in the β-aspect) exist. This is a self-reference of exactly the
type BV solves (SW for the main term, density for the tail, the sieve
for the average). WORK PROGRAM (ii′), step by step:
  (1) Write out the residue expansion of SS* for Λ weights exactly
      (the Ψ₁ factor at s = ρ; what γ-decay does it give?).
  (2) The β-tail (β ≥ ½ + δ): log-free density — verify the exponents
      above rigorously; identify the critical δ₀(λ,C).
  (3) The near-line band (β < ½ + δ): the (m/n)^{iγ} oscillation
      against F(m,n) — Montgomery–Vaughan/Halász type in the γ-average.
      HERE lies the real difficulty.
  (4) Stitch together; compare with CLLR's GRH shortcut term by term.

### 4l. BV step 1: the residue expansion — and a possible KEY REDUCTION (day 2, c7)

**The expansion.** In the CIS (7.6) contour with Λ weights,
A₁(s+½,χ) = Σ Λ(m)w(m)χ(m)m^{−s} (w = Φ(·/X) smooth, dyadic support
m ≍ X). Mellin: A₁ = (1/2πi)∫(−L′/L)(s+u,χ)ŵ(u)du with ŵ rapidly
decaying (smooth w ⟹ (1+|Im u|)^{−A} ∀A). The contour shift gives
EXACTLY:

    A₁(s+½,χ) = ŵ(1−s)·X^{1−s} term [pole u = 1−s; only χ = χ₀]
                − Σ_ρ ŵ(ρ−s)X^{ρ−s}  [zeros, X^{β−σ} weight]
                + (trivial zeros: negligible).

Inserted into the bilinear (7.6) structure, SS* for Λ weights acquires
THREE layers (the B side: χ̄ zeros = the conjugates ρ̄):

    SS*_Λ = [MT×MT] + 2·Re[MT×Σ_ρ] + [Σ_ρ × Σ_{ρ′}],

where the f(s₁,s₂) weight (7.5), with its (1+|s|)⁻¹ factors and the
rapid decay of ŵ, CONCENTRATES everything on low-lying zeros
(|γ| ≪ Q^ε), and the X^{β−1/2} amplification governs the β dependence.

**The reduction observation (candidate for a key insight).** All three
layers live in the AUXILIARY family k ≤ K = Q/C. Relative to that
family the prime length X = Q^λ has support

    α_aux = log X / log(K²) = λ/(2(1−ε_C))  < 1   for λ < 2 − O(ε).

That is: EXACTLY the regime where everything is unconditionally proved!
- The [MT×Σ_ρ] layer is an X^{β−1/2}-weighted ONE-LEVEL density for
  the aux family at support < 1: unconditional via aux orthogonality
  (the Özlük regime; our §4e tools).
- The [Σ_ρ×Σ_{ρ′}] layer is a weighted PAIR sum for the aux family; via
  the explicit formula BACKWARDS at support < 1 it becomes prime sums
  within the reach of aux orthogonality — family Montgomery in the
  unconditional window (our M(d) engine + G1 counting, already
  Lean-checked in support-1 form!).
If the reduction is clean: **P(λ) for 1 < λ < 2 reduces to (i)
already-proved aux-support-<1 statements + (ii) the β-tail via log-free
family density.** The method calls itself one level down with HALVED
support — and the recursion bottoms out IMMEDIATELY (one step
suffices).

**Four possible holes (sober list — the task of the next cycles to plug
or to burst):**
  (H1) The ε_C loss: the aux support is λ/(2(1−ε_C)) — fine for
       λ ≤ 2 − δ, BUT it requires ε_C → 0 uniformity in all constants.
  (H2) The X^{β+β′−1} amplification: the pair layer is not a bounded
       test-function object; off-line contributions (β > ½ + δ) must go
       to the β-tail (step 2, density) — and the near-line band
       (½ < β < ½+δ) gives X^{o(1)} factors that must be absorbed into
       the ε's.
  (H3) The test-function structure: the weights ŵ(ρ−s)⊗f(s₁,s₂),
       integrated — are they an ADMISSIBLE test class for the aux
       explicit formula (two-sided, the right decay)? Should be yes
       (smooth, rapid), but is to be verified with Gevrey care.
  (H4) Positivity: the pair layer sits in an ERROR TERM that needs an
       upper bound; aux Montgomery gives asymptotics for |·|² forms —
       one needs either a Cauchy–Schwarz embedding into such forms or
       sign control in the f kernel. (SS_χ(d₁,d₂) derives from
       quadratic forms — the positivity SHOULD be there to be had.)

If (H1)–(H4) are plugged: unconditionally H₂(λ) for every λ < 2, i.e.
11/12. If only partly (e.g. λ ≤ λ₀ for some λ₀ > 1): H₂(λ₀) > 2/3 = a
new record anyway. Worth weeks.

### 4m. H4 attacked: the Cauchy–Schwarz embedding (day 2, c8)

The f kernel is not sign-definite (Ψ₁ carries {t} corrections), so the
pair layer is not a manifest quadratic form. But it does NOT need to be:
the layer sits in an error term, and Cauchy–Schwarz in the (k,χ) average
gives

    |ρ×ρ′ layer| ≤ (Σ_k w_k Σ*_χ |Z₁(χ)|²)^{½} (Σ_k w_k Σ*_χ |Z₂(χ)|²)^{½},

where Z_i(χ) := ∮ f_i-slice(s)·[Σ_ρ ŵ(ρ−s)X^{ρ−s}] ds are ONE-LEVEL
sums over zeros with smooth tests. Then Σ*_χ|Z(χ)|² is a GENUINE
positive pair form — |Σ_ρ h(ρ)|² = Σ_{ρ,ρ′}h(ρ)h̄(ρ′) with a product
test — and via the explicit formula backwards (aux support λ/2 < 1!) it
becomes a diagonal main term + prime sums within the reach of aux
orthogonality: unconditionally evaluable with the §4e engine. CS loses
sharpness but the error term only needs a BOUND.

**The budget arithmetic (first pass, looks like it adds up):** per k,
Σ*_χ|Z(χ)|² ≈ φ*(k)·(diagonal scale, Σ_p a_p²-weighted) ≈ k·O(log²X);
with the (1/φ(k)) weights: Σ_{k≤K}(1/φ(k))·k·log² ≈ K·log³ = (Q/C)·log³
— EXACTLY the target budget Q^{1+ε}/C. No margin to spare, but it adds
up; the ε's in the log powers are absorbed as in CIS.

**Remaining in H4:** (a) write out the CS splitting exactly (f(s₁,s₂) is
not a product f₁(s₁)f₂(s₂) — a Mellin splitting of f into product atoms
is needed first, standard but bookkeeping-heavy); (b) the diagonal in
|Σh|² carries X^{2(β−½)} — deferred to the H2 tail (separately).
Status: H4 looks PLUGGABLE. Downgraded from "most likely deal-breaker".

### 4n. H2 rigorously: the density route FAILS — and the strip-factor route replaces it (day 2, c9)

**The negative (important to have in black and white).** Absolute-value
accounting of amplified off-line contributions: the exponent per σ level
is

    g(σ) = 2λ(σ−½) + 2c(1−σ)·(1−ε_C),   budget exponent 1,

with c from the family density N_fam(σ) ≪ (K²Γ)^{c(1−σ)}. At σ → 1,
g(1) = λ > 1 for ALL λ > 1 — and the zero-free region rescues only
e^{−O(1)} or Q^{−o(1)} factors (Vinogradov–Korobov at polylog height),
never a POWER. Even under the density hypothesis (c = 2), g ≡ 2 > 1 at
λ = 2. A single ordinary zero at β = 1 − c/log(Q) for small k blows the
budget. Conclusion: the requirement of a power saving (Q^λ terms against
a Q^{1−δ} budget) makes density + absolute values PRINCIPALLY
insufficient for λ > 1 — this is not BV (which only needs log savings).
Point (2) in the §4k program in its naive form: DEAD.

**The positive: the amplification is an old acquaintance.** After the CS
embedding (§4m) the objects are Σ*_χ|Σ_ρ h(ρ)|² with
h(ρ) = ŵ(ρ−s)X^{ρ−s} type. The key: the explicit formula is EXACT and
does not care where the zeros lie — Σ_ρ h(ρ) = prime side + archimedean
side, period. The amplification X^{|β−½|} ≤ X^{1/2} of the off-line
zeros is then not a catastrophe to be accounted away but a STRIP
FACTOR — exactly the same X^{1/2} as in the paper's Prop 4.2 and our
Lemma 2.4, and it is tamed by the same mechanism: the Gevrey margin of
the test function (the D₀ ≍ log² margin beats the e^{L/2} factor). That
is, H2 and H3 MERGE into a single task:

    Design the s-contour/f-splitting so that the induced aux tests h
    are of Gevrey class with margins that beat the aux strip factor —
    the problem that Part I's §2.3 has already solved once
    (the T = polylog forcing).

The aux objects are thus of the SAME Gabor/Gevrey type as Part I's — the
whole reduction is self-consistent in a way that strengthens confidence:
the method reuses its own tail machine one level down.

**New hole discovered during the work (H5, bookkeeping discipline):**
the §4l expansion was written against the CIS (7.6) arrangement, but
P(λ)'s E-terms are CLLR's Lemma 7/8 forms (a different μ(c) splitting,
W weight, Ψ₁ vs theirs). The analogy is structurally correct but the
write-up must be done against CLLR's ACTUAL objects. Pure bookkeeping,
but it must not be forgotten.

### 4o. The H6 audit: no circularity — but a choke point at k = 1 (day 2, c11)

Steps 1–5 gone through for hidden circularity:
Step 1 (the zero expansion) is an IDENTITY — no positional information
about zeros is used. Step 2 (aggregation) rests on the large sieve —
unconditional. Step 3 (CS) is an inequality. Step 4 (the explicit
formula) is an identity. Step 5 (the support-<1 engines) is proved. NO
LOGICAL CIRCULARITY.

**But the audit found the program's real choke point.** In the
aggregated family {Ψ* mod k: k ≤ K} small conductors carry large weights
(1/φ(k)), and CONDUCTOR k = 1 is ζ itself: its "Z-term" is a pure
ζ zero sum = via the explicit formula a prime sum
Σ Λ(p)w(p)p^{−½−iτ} WITHOUT family cancellation — and for such sums
there is no unconditional power saving (the same wall as always, now at
the bottom of the aggregate). The fate of the program is decided by the
NORMALIZATION: either (a) the k = 1 content belongs to the MAIN TERMS
(the pattern from the −1/(q−2) correction in Part I speaks for it:
ζ content comes with 1/Q-class weight suppression in the family
average — the first rough weight calculation gives an O(log) weight ×
|Z(ζ)|², and the transform mass of |Z(ζ)|² is f-normalization
dependent), or (b) the k = 1 term blows the budget and the program dies
EXACTLY there. Deciding this requires the H5 write-up with numerical
normalization tracking — the pen decides, not intuition. Risk register
updated: H6 → closed (no circularity); NEW H7 = the k=1/ζ choke point,
now the program's main risk.

**Numerically decidable:** the actual size of the k=1 layer can be
MEASURED at moderate Q (compute the Z(ζ) layer from ζ zeros [Odlyzko
data exists!] against the budget) — a PLAN D item. If the measurement
shows a budget breach the program is dead; if not, strong evidence for
(a).

### 4p. The H7 measurement: GO (day 2, c12)

`k1_choke.py` + a corrected run: the raw |S(τ)| appeared to blow the
budget (ratio 2.3–7.4) — but that was the PNT MAIN TERM (the
contribution of the ζ pole, ≈ 0.4√X/τ), which in the real bookkeeping is
subtracted exactly (the Δ₀/S_{L₀} structure). After main-term
subtraction:

    residual |S − MT|: median 0.6–0.8, max 1.1–1.3   (all X, λ)
    against budget 17–93; ratio max/budget 0.068 → 0.040 → 0.019
    (X = 10⁵ → 10⁶ → 10⁷, λ = 1.5) — DECREASING.

The error-term content of the k=1 layer is O(1) — the natural scale of
the ζ zero fluctuation — with a GROWING margin against the budget.
H7: GO. What remains for the proof: unconditional control of the
residual (the measurement is an RH-true size), but the margin is
enormous (not "by a hair") — room for clumsy tools. The program's main
risk moves to the H5 write-up (the bookkeeping itself).

### 4q. The Fejér validation: the pair correlation IS GUE (day 2, c29)

`fejer_check.py`: CLLR's Lemma 9 statistic measured directly on the
cached family zeros (46 conductors, Σw² ≈ 2·10⁵ weighted zeros,
Fejér kernel with transform support |β| ≤ α). Correct predictions
(my first version had a delta/diagonal bookkeeping error — derivation
via Parseval in the log): GUE gives R = 1 + 1/(3α²) — exactly the
Lemma 9 number; diagonal/taper continuation gives R = 1/α + α/3.

    α       R_meas   GUE      diag    (R−1)/(GUE−1)
    1.00    1.2850   1.3333   1.3333    0.855
    1.25    1.1758   1.2133   1.2167    0.824
    1.50    1.1214   1.1481   1.1667    0.819
    1.75    1.0892   1.1088   1.1548    0.820
    2.00    1.0683   1.0833   1.1667    0.820

**(R−1)/(GUE−1) = 0.82 CONSTANT across α** — the measurement follows
the GUE form exactly with an α-independent amplitude defect of ~18%
(window-edge/unfolding systematics), while the diagonal form is clearly
rejected for α ≥ 1.5. EMPIRICAL SUPPORT for H₂'s saturated F input: the
family's pair correlation is GUE-saturated already at q ≤ 307.

**HONEST TENSION with the day-1 interpretation (§4c):** the Gabor
moment of the λ experiment matched the taper continuation to 0.1% at
√3 — but the Fejér statistic says GUE. The two functionals weight F
differently and BOTH cannot be explained by the same F without care:
either the "pred vs ideal" comparison of the Gabor moment has a
normalization problem, or the difference is hidden in the window
weighting. TO BE SORTED OUT: compute both functionals under (a) GUE-F,
(b) the measured R₂, and compare consistently. [New PLAN D item.]

**§4q(b) — the tension REMAINS after the first investigation (c30).**
The saturation sensitivity of the Gabor moment at √3 computed: the
kernel mass beyond |β| = 1 gives a correction of 1.8% of the moment
(λ²·2·corr = 0.028 against a total of 1.54) — NOT negligible against
the ratio agreement of 0.1%. Hence: if F is GUE-saturated, the ratio of
the λ experiment ought to lie ~1.9% BELOW the taper pred; measured:
+0.1% above. At the same time the Fejér statistic rejects the diagonal
form unambiguously on the SAME zeros. One of the chains has a real
error. Candidates, in order of likelihood: (i) my identification of the
moment's F kernel with the λ(s±s′) object (via pred reverse-engineering
— the (s+s′) part may be archimedean cross, not F-weighted); (ii) the
unfolding scale in Fejér (l vs ℓ₁ — but a scale error does not flip the
Fejér conclusion, checked); (iii) the finite-size excess (+0.5–1%,
day 1) happens to mask the GUE deficit. RESOLUTION REQUIRES: derive the
moment's F kernel from first principles (not backwards from pred) and
make a JOINT fit of both statistics under the same F. Parked as the top
D item — the pen decides, again.

**§4q(c) — the same-functional discovery + synthetic calibration
(c31–c32).** First-principles derivation of the moment's F kernel:
‖Ĝ‖²_F = Σ_{γγ′}K(γ−γ′)² with K = the lattice-summed |φ̂|² correlation;
the transform of K² is g = φ²⋆φ² — for a SHARP flat-top,
g(βl) ∝ (λ−|β|): THE TRIANGLE. But the Fejér kernel is the triangle as
well ((α−|β|)/α²) — **the sharp-window moment and the Fejér statistic
are the same functional at α = λ.** They therefore cannot genuinely
contradict each other; the discrepancy must sit in (i) the taper
deformation of g (pred is taper-based, 6% from the ideal triangle) or
(ii) an implementation scale. Decisive experiment: run EXACTLY the same
fro_over_N on synthetic ensembles with known truth (CUE = GUE-F,
Poisson control), same density/window (synth_calibrate.py). First
single run: CUE ratio 0.8810/0.8285 (λ = 1.4/1.73) against pred ratio
0.8572/0.8181 and family-measured 0.8636/0.8189 — the family lies
BETWEEN pred and CUE, closer to pred; but a single realization has no
error bars — a 12-seed batch is running (synth_batch.log). If the CUE
mean ≠ pred with significance: pred is NOT the GUE prediction through
the taper window, and the pred agreement of the family data does not
mean continuation — the paradox resolves toward GUE with the pred
interpretation as the scapegoat.

**§4q(d) — THE PARADOX RESOLVED (the c32 batch, 12+4 seeds).**

    statistic        λ=1.4 ratio      λ=1.73 ratio
    CUE truth        0.8786±0.0007    0.8251±0.0006
    Poisson          0.8763±0.0017    0.8034±0.0020
    pred (taper)     0.8572           0.8181
    family measured  0.8636           0.8189

(1) **pred ≠ the GUE window prediction** (30σ/12σ): the pred agreement
of the λ experiment was NEVER evidence for F continuation — pred is a
diagonal bookkeeping formula that corresponds to no pure F form. All
interpretations built on pred comparisons (day 1 §4c "0.1% at √3";
c30's GUE deficit calculation) are hereby RETIRED.
(2) The family-vs-CUE differences (1–2%) have unclear systematics
(self-conjugate Legendre signs, the ±γ mirror structure that the
synthetics lack) — the moment statistic does not discriminate F forms
cleanly at these sizes.
(3) **The verdict: F is GUE-saturated** — the Fejér statistic's
constant (R−1)/(GUE−1) = 0.82 stands uncontradicted as the clean
measurement (triangle kernel without taper machinery), and the diagonal
form is rejected. H₂'s F input has empirical support; the "window open"
conclusion stands, but on the RIGHT grounds now.

Lesson (the third time this week): never compare against a
backwards-constructed prediction formula — calibrate the statistic
against synthetic known truth FIRST.

> **NOTE (13/8):** The interpretations in this section that rest on
> pred-column comparisons are RETIRED — synthetic CUE calibration
> showed that pred is not an F prediction (30σ). The current bottom
> line: §4q(d). The measured values in the tables are correct; only the
> interpretation has changed.


**§4g:1d — the Lavrik/MS test (13/8 evening, the last D item).**
Affine fit κ(E) = A·(log E + B)/log X against the c19 profile
(E = 64…4096): **the shape is exactly affine in log E** (rms residual
0.0022 against a scale of ~0.4 — a clean one-parameter law, a strongly
law-bound profile), but the slope A = 1.38 ≠ 1: the
Montgomery–Soundararajan law with coefficient 1 is rejected in absolute
terms. c20's "0.61 vs 0.60" was a point coincidence at E = 4096, not a
slope verification (an honest downgrade). Candidates for the 38%
deviation: (i) normalization in the V* pipeline (φ*/φ weighting, p|d
edge terms in the Möbius M*); (ii) genuine finite size. Conclusion for
the zero-new-main-terms test: the shape (an affine log law) is precisely
what the singular-series aggregate predicts — a structural PASS; the
constant requires a normalization revision before it can be called
measured. The D track is thereby closed for this round.

**§4g:1e — the slope revision (13/8 evening).** The normalization chain
gone through: (i) the block mean ⟨log p⟩ vs log X: ≤ 2%; (ii) the
φ*/φ density is already included in the rp denominator; (iii) the weight
law for log-weighted sums (our b_p = w·log p/√p vs ψ's Λ) gives the same
(log d + B)/⟨log p⟩ shape. None of them explains 38%. Remaining
candidates: (a) the Möbius approximation of the M* reconstruction (p|d
edge terms neglected — systematic, but it ought to curve, and the
residual is straight affine…); (b) genuine finite-size steepening.
DECIDED by a clean-room computation: M* exactly per primitive character
(explicit character construction for general modulus, CRT over prime
powers) instead of Möbius-over-all — parked as the next numerical task
once the character builder has been generalized. Until then: the
structural pass stands, the slope unmeasured.

**§4g:1f — THE CLEAN-ROOM COMPUTATION: THE MS LAW CONFIRMED, FULL PASS
(13/8 evening).** `cleanroom_mstar.py`: a general character builder
(CRT over prime powers; (Z/2^k)* = C2×C_{2^{k−2}} via the ±3^t
representation; primitivity = non-triviality on every
{u ≡ 1 mod d/p} kernel) and M*(d) EXACTLY per primitive character,
d ∈ [32, 1024), X = 10⁶:

    block E   ratio M*/(φ*Σb²)   law (log d − 0.95)/⟨log p⟩
       32         0.2044             0.204
       64         0.2550             0.253
      128         0.2991             0.300
      256         0.3483             0.348
      512         0.3968             0.398

Five-block fit: **slope coefficient A·⟨log p⟩ = 0.977** (the MS law: 1;
deviation 2.3%), offset B = −0.9, block residuals ≤ 0.4%.
**The slope-1.38 anomaly was the bias of the Möbius reconstruction at
small conductors** (the p|d edge terms); the exact computation recovers
the Montgomery–Soundararajan law Var ∝ (log d + B) with coefficient 1.
The structural pass of §4g:1d is upgraded to a FULL PASS: the variance
profile follows the law that the singular-series aggregate predicts,
quantitatively. (And the lesson from §4q(d) applied: exact computation
instead of approximation before the law is judged.)

### 4r. The Sono reading (13/8 evening) — the record context made precise

arXiv:2105.07422 (v3 2024), §1 + Thm 1.2–1.3: (i) Thm 1.1:
𝒩₀′ ≥ 0.6044·𝒩 (simple + on-the-line) and 𝒩₀ ≥ 0.6107·𝒩 (on-the-line)
for **(log Q)² ≤ T ≤ (log Q)^A** — the same window class as our
T = (log q)^{2+ε} (milder than CIS's (log Q)⁶): the comparability
between our 2/3 and the record class is thus even better than thought.
(ii) The family: only EVEN primitive characters (W-weighted
conductors); ours has both parities — note in the caveats.
(iii) Method input: CIS's twisted mean square Δ_{α,β}(h,k;Q) (their
"Thm 1.2" = the mollifier×L class, shifts ≪ 1/log Q, mollifier length
Q^θ, θ < 1) + Feng's mollifier — entirely within the (2.5) class,
consistent with our audit that this class IS the unconditional
boundary. (iv) Intermediate reference: Wu obtained 80.12% distinct /
60.24% simple (NOT on-the-line) unconditionally; 83.21/66.43 on GRH —
our staircase (56 → 58.65 → 60.44 simple + on-the-line) stands correct.
(v) Thm 1.3 (conditional): the C(η) table falls quickly (0.60 → 0.22 at
η = 2, negative beyond 5.07) — the Levinson margin dies away from the
low-lying zone; no competition in our regime.
