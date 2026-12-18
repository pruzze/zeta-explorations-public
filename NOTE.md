# Numerical companion to "More than two thirds of the zeros of the Riemann zeta function lie on the critical line"

**Status:** informal research note, 2026-08-11. Computations by Claude (Opus 5) in a
Claude Code session guided by Fredrik Prüzelius. Code: `~/Dev/zeta-explorations/`
(numpy, plus scipy for the LP; total runtime of every experiment below is under
five minutes on a laptop).

## Summary

We numerically replicate the core machinery of the recent unconditional result
that at least 67.25% of the nontrivial zeros of ζ(s) are simple and lie on the
critical line [Claude 2026, "the paper"], and report four small additions:

1. **Replication.** The paper's Weil-form Gram matrix built from Odlyzko's zero
   tables agrees with the prime-side evaluation to relative error **5.7·10⁻¹⁰**
   (§1), and the paper's inertia certificates behave exactly as claimed on both
   real and adversarial synthetic configurations (§2).
2. **Theorem D observed in data.** The interior rank–trace certificate,
   evaluated on windows from T = 600 up to the 10²²-nd zero, rises monotonically
   toward its asymptote, and the Montgomery–Taylor window overtakes the flat
   window at height ≈ 10¹² — the finite-height emergence of the 0.6725 vs 2/3
   separation, at ~20σ significance (§3).
3. **A quantitative closure.** The natural "termwise" route to making the
   Chirre–Gonçalves–de Laat gain (F(α) ≥ 0 outside [−1,1]) unconditional fails,
   and we compute the exact trade-off curve showing why: strip positivity of the
   kernel costs more than the gain once the strip depth exceeds ≈ 0.06 mean
   spacings, while zero-density theorems only suppress depths ≳ 1 (§4).
4. **Fourth-moment empirics at the 10²²-nd zero.** The normalized traces
   R₃, R₄ of the paper's Gram matrix — unconditionally unknown, and the input
   that would raise the simple-on-line proportion to 13/18 — are measured and
   found consistent with the sine-kernel predictions 2 and 13/4 after
   finite-size corrections (§5).

Items 1–2 are verification; 3–5 are, to our knowledge, new measurements,
though none moves the theoretical frontier. Notation follows the paper:
λ = 1 throughout, windows φ are flat-tops with C³ ramps
ϱ(x) = x − sin(2πx)/2π, Ĝ is normalized so an isolated simple zero has
eigenvalue 1.

## 1. The explicit-formula identity

The paper's matrix G_kl = W(f_k, f_l), for the Gabor family f_k = φ(u)e^{−iτ_k u}
on I = (600, 1200], λ = 1, was computed two independent ways: from the first
2080 zeros (Odlyzko), and from the prime side of Weil's explicit formula —
35 prime powers n ≤ 95, the Γ′/Γ density via Stirling, and the pole term.
With the closed-form transform of the C³ taper and Simpson quadrature at
dτ = 0.01:

```
max |G_prime − G_zero| / max |G_zero|  =  5.7·10⁻¹⁰    (paper §8(1): 1.1·10⁻⁸)
N(I) = 472,  both traces = 471.4540,  both C = (tr)²/tr² = 328.27
```

All 435 eigenvalues of Ĝ are positive (min 3.2·10⁻⁹), as RH at this height
requires.

## 2. Certificates on adversarial configurations

The rank–trace certificate (the paper's Prop. 4.4(ii)),
cert = 4 tr Ĝ − 2N(I′) − ‖Ĝ‖²_F, was evaluated on the true configuration and
on synthetic ones where ordinates are moved off-line in conjugate pairs at
depth δ (a pair contributes 2Re[vv^T], v_k = φ̂(γ − iδ − τ_k)):

| configuration | s₁ true | cert | n₊ ≤ s₁+p? |
|---|---|---|---|
| true zeros | 510 | **+188.7** | 411 ≤ 510 ✓ |
| all paired, δ = 10⁻⁴ | 0 | −976.7 | 414 ≤ 510 ✓ |
| all paired, δ = 0.45 | 0 | −1718.6 | 353 ≤ 510 ✓ |
| half paired, δ = 0.05 | 255 | −310.8 | 412 ≤ 510 ✓ |

The certificate certifies 189 of 510 zeros in I′ simple-on-line from trace
data alone at this (very low) height, never overcertifies, and detects
pairing at depth 10⁻⁴ — visually indistinguishable from the true
configuration — through the Frobenius norm, exactly the mechanism of the
paper's §8(5): tr Ĝ is configuration-independent while pairing inflates
‖Ĝ‖²_F.

## 3. Theorem D emerging from the zeros

Interior reading cert/N′ = 2 − Σ_pairs Φ(γ−γ′)²/(LΦ(0))²/N′ with fixed ramp
width w = 1 (so the taper cost vanishes as L → ∞), flat vs Montgomery–Taylor
window v*(s) = cos(√2 s). Errors are 10-block jackknife; the MT−flat column
is jackknifed on the correlated difference:

| window | L | N′ | flat | MT | MT − flat |
|---|---|---|---|---|---|
| [600, 1200] | 4.56 | 510 | 0.4126 | 0.4010 | −0.0116 |
| [25000, 50000] | 8.29 | 34951 | 0.5562 ± 0.0072 | 0.5526 ± 0.0073 | −0.0036 ± 0.0001 |
| zero #10¹² (γ ≈ 2.7·10¹¹) | 24.48 | 9767 | 0.6423 ± 0.0024 | 0.6452 ± 0.0026 | **+0.0029 ± 0.0002** |
| zero #10²¹ (γ ≈ 1.4·10²⁰) | 44.58 | 9573 | 0.6506 ± 0.0029 | 0.6547 ± 0.0029 | +0.0042 ± 0.0001 |
| zero #10²² (γ ≈ 1.4·10²¹) | 46.83 | 9554 | 0.6565 ± 0.0032 | 0.6609 ± 0.0032 | +0.0044 ± 0.0002 |
| **T → ∞ (Thms B, D)** | | | **2/3** | **0.67250** | **+0.0058** |

Two things are visible. First, the slow 1 − O(1/L) convergence of
Remark 5.9 (with ramp width proportional to L the certificate saturates at
≈ 0.577 instead — we measured this too). Second, at low heights the MT window
*loses* to flat (finite-taper costs dominate), and the asymptotic ordering
— the content of Theorem D — takes over around height 10¹². The sign flip is
significant at ~15–40σ.

A side result: stacking m windows into one md-dimensional Gabor system
collapses, by the Poisson summation identity (paper Lemma 2.2), to the single
window v_eff = Σψᵢ² — verified numerically to 3·10⁻⁷ (stack and effective
certificates both equal 188.41 at T = 600). So the (tr, ‖·‖²_F) reading gains
nothing from multiple windows, consistent with the paper's "no window does
better".

## 4. The termwise route to the CGdL20 gain, closed with constants

On RH, Chirre–Gonçalves–de Laat improve the simple-zero proportion to 0.6792
by using kernels r with r̂ ≤ 0 outside [−1,1], exploiting F(α) ≥ 0 there:
Σ m_ρ² ≤ N·R[r], R[r] = r̂(0) + ∫₋₁¹|α| r̂, provided r ≥ 0 **termwise** on ℝ.
The paper notes such majorants "operate in a different regime" than its
optimality statement. Can the mechanism be made unconditional? Off the line
the pair terms sit at complex arguments, so termwise positivity must hold on
a strip: Re r(x + iδ) ≥ 0.

Solving the LP over piecewise-linear r̂ (knot 0.01–0.02, x-grid to 60):

**(a) Real-axis positivity only (RH regime), by support A of r̂:**

| A | 1.0 | 1.1 | 1.2 | 1.5 | 2.0 | 3.0 |
|---|---|---|---|---|---|---|
| R | 1.3272 | 1.3266 | 1.3252 | 1.3213 | 1.3211 | 1.3207 |
| ≥ simple | 0.6728 | 0.6734 | **0.6749** | 0.6787 | 0.6789 | 0.6793 |

The endpoints validate the pipeline: A = 1 reproduces the Montgomery–Taylor
value 1/c₁* = 1.32750 and A = 3 reproduces CGdL20's 0.6792. The new point is
A = 1.2: **45% of the CGdL20 gain lives within support A < 6/5**, the range
where Huxley's density theorem N(σ,T) ≪ T^{(12/5)(1−σ)} could in principle
absorb deep off-line zeros (kernel growth e^{4πAδ̂} vs density suppression
e^{−4.8πδ̂} in mean-spacing depth δ̂).

**(b) Adding strip positivity Re r(x+iδ) ≥ 0 for δ ≤ d₁ (A = 1.2):**

| d₁ | 0.01 | 0.02 | 0.05 | 0.08 |
|---|---|---|---|---|
| ≥ simple | 0.6747 | 0.6740 | 0.6695 | 0.6612 |

Strip-positive kernels exist (the LP moves the kernel's zeros off the real
axis), but the cost is steep and linear: the gain over 2/3 vanishes at
**d₁ ≈ 0.06** (refined scan: above 2/3 at d₁ = 0.060, below at 0.065;
knot 0.01). Since density theorems only give suppression factor
e^{−4.8πδ̂} (≈ 0.35 at δ̂ = 0.07 — a constant, not a small number), the depth
region δ̂ ∈ (0.07, ~1) is covered by neither tool, and a single O(N) layer of
pairs there erases a gain of order 0.01. **The termwise mechanism cannot be
made unconditional as stated.** What remains open is a hybrid in which the
paper's inertia reading — which controls cross terms globally rather than
termwise — carries a CGdL20-type correction; the LP above quantifies exactly
how much such a hybrid would need to recover.

## 5. Moments of the Gram matrix at the 10²²-nd zero

The paper's conditional route to 13/18 ≈ 72.2% simple-on-line (its §7.5(f))
needs the fourth moment of Ĝ, equivalent to Hardy–Littlewood-strength prime
correlations. We measured R_k = tr(G̃^k)/(d·l^k), k ≤ 4, on short windows
(λ = 1, w = 1) at four heights. The k = 1, 2 rows are theorems and calibrate
the taper; k = 3, 4 are the unconditionally unknown quantities:

| height | L | R₁ (taper theory) | R₂ (taper theory) | R₃ | R₄ |
|---|---|---|---|---|---|
| [4000, 8000] | 6.46 | 0.8616 | 1.0414 | 1.390 | 1.977 |
| #10¹² | 24.48 | 0.9507 (0.9507) | 1.2276 (1.2304) | 1.782 | 2.798 |
| #10²¹ | 44.58 | 0.9728 (0.9729) | 1.2771 (1.2763) | 1.886 ± 0.014 | 3.015 ± 0.036 |
| #10²² | 46.83 | 0.9741 (0.9742) | 1.2754 (1.2790) | 1.878 ± 0.010 | 2.997 ± 0.028 |
| 1/L → 0 extrapolation | | 0.990 | 1.310 | **1.953** | **3.155** |
| sine kernel m_k(1) | | 1 | 4/3 | **2** | **13/4** |

The 4-decimal agreement of R₁, R₂ with taper theory at the two highest
heights validates the measurement. R₃ and R₄ then land within 2–3% of the
sine-kernel values after linear extrapolation in 1/L (which legitimately
removes the leading taper corrections, since η = 2/L), with per-k deficits
scaling like k·(taper deficit) as finite-size effects should. This is
empirical support — at heights where such traces do not appear to have been
computed before — for precisely the HL*(4, λ) input the paper's conditional
program requires. It proves nothing (any hypothesis agreeing with the sine
kernel to this order survives), but the alternative-hypothesis scenario of
[BGSTB, arXiv:2508.10857] would have to hide in the residual few percent.

## 6. What we take away

The frontier did not move here, and the pattern matches the paper's own
account of its first phase: independent attempts converge onto the known hard
core. The concrete open doors, in increasing order of ambition:

1. **The family-averaged Theorem E** (paper Remark 7.2(iii)): 2/3 for
   Dirichlet L-functions averaged over χ mod q, q → ∞, T a power of log q —
   flagged by the paper as requiring a Gevrey-class taper "and is not carried
   out here". Well-scoped; the averaging direction is favourable since the
   inertia inequality is linear in tr and ‖·‖²_F. **We have begun this: see §7.**
2. **Higher derivatives** ξ⁽ʲ⁾, j ≥ 2, by the paper's §4–6 pipeline
   (it carried out ξ′ only).
3. **The inertia–CGdL20 hybrid** of §4 above: prize capped at +0.009 by the
   paper's Remark 1.1, but it is the only visible crack toward >0.6725 at
   bandwidth 1.

## 7. Toward the family-averaged Theorem E

We have assembled the scaffold for door 1 (working notes: `gevrey-family.md`;
target: for q prime, at least 2/3 of the low-lying zeros of L(s,χ) are simple
and on the line on average over χ mod q, with T a power of log q). The three
required family-averaged evaluations reduce, via character orthogonality, to
(a) an empty-or-tiny n ≡ 1 (mod q) sum for the trace, (b) Montgomery's
diagonal plus an m ≡ n (mod q) off-diagonal that elementary counting kills
with a q^{λ−1} factor (Lemma G1 below), and (c) an ordinate-tail estimate
where the paper's C³ taper fails at polylog heights and a Gevrey-2 taper
repairs it — this last is what sets T = (log q)^{2+ε}. We measured
the Gevrey ramp's transform decay:

```
|∫₀¹ ϱ_G′(y) e^{−iβy} dy| ≈ e^{3.0 − 1.30√β}   (R² = 0.993, β ∈ [100, 2000])
```

Because the tail bound must hold in the strip |Im z| ≤ ½ (off-line zeros),
it carries a factor X^{1/2} = (qT)^{λ/2}; beating it needs
2c√(wD₀) ≥ (λ/2)log(qT), i.e. D₀ ≍ (log qT)²/27 and hence
T = (log q)^{2+ε} — exactly the paper's "T as small as a power of log q",
with exponent and constant now explicit.

As numerical scaffolding we built the family lab at q = 19: zeros of all 17
non-principal L(s,χ) to height 66 via Hurwitz zeta (rotated Z-functions real
to 10⁻¹⁰, validating root numbers via Gauss sums), and verified the
**per-character Weil identity** — zero-side Gram = μ_χ + P_{X,χ} prime side,
no pole term — to median relative error 5·10⁻⁶ across the family. The
orthogonality collapse of (a) is literal at this conductor: there are no
prime powers ≡ 1 (mod 19) below X ≈ 98, so the averaged prime density is a
pure −1/(q−2) correction; its rms drops from 0.77 per character (the same
size as the archimedean density, 0.69 — per-χ the prime "noise" is as large
as the signal) to 0.045 in the family average. The averaged second moment,
1.292·N against the Montgomery target 4/3, is consistent at this small
conductor's finite-size level. Remark 7.2(iii)'s mechanism, in other words,
is visible in data at q = 19.

**Update — the q-sweep and Lemma G1.** Two subsequent developments
strengthen §7 considerably (details in `gevrey-family.md`):

*Lemma G1.* The family-averaged off-diagonal (m ≡ n mod q) in the second
moment turns out to need no Montgomery–Vaughan input at all: elementary
counting gives it as ≪ X(log X)³/q + √X(log X)²/√q, i.e. relative error
q^{λ−1}-powers for fixed λ < 1, and the λ(q) = 1 − 1/loglog q endgame
recovers 2/3 − O(1/loglog q). The "load-bearing wall" reduced to careful
bookkeeping; the heaviest remaining item is the Gevrey port of the paper's
tail proposition.

*G1-reduction drafted (R1–R6).* The averaged second moment has been
threaded through the paper's §5 machinery: the pair weight
min(T, |log m/n|⁻¹) assumed by Lemma G1 is certified by the paper's
(5.10) with prefactor 2πbL; the end-effect lemma must be (and is) run on
the χ-averaged bilinear form, where orthogonality replaces the fatal
per-character √X-bound by l_q²; the cross terms resolve by parity onto
n ≡ ±1 (mod q)-classes — a structure verified in data at q = 43, where
128 = 2⁷ ≡ −1 contributes its predicted amplitude (measured rms
0.0908/0.0906 vs 0.0893 predicted). Montgomery–Vaughan enters at exactly
one point (the −1/(q−2)-correction), as in the ζ-proof.

*G2 drafted.* The Gevrey port of the paper's tail proposition (Prop 4.2)
is now written out in the working notes: the strip bound
|φ̂(r−iy)| ≤ X^{1/4}C_G(1/r)e^{−c√(wr)}, the per-zero norm, and
conductor-aware zero counting give θ₀^G ≪ X^{1/2}L log(qT)e^{−2c√(wD₀)},
whence D₀ ≍ (log q)² and T = (log q)^{2+ε}. A numerical companion
(`tail_demo.py`) exhibits the real-axis contrast at T = 600: the C³ tail
decays like D₀⁻⁶, the Gevrey tail tracks e^{−2c√D₀} over four decades,
crossover at D₀ ≈ 50, and a 7400× Gevrey advantage by D₀ = 160.

*The q-sweep* (q = 19, 43, 101, 163; powered by a vectorized
Euler–Maclaurin Hurwitz zeta validated to 1.5·10⁻¹³, whole-family runtime
40 s at q = 163): the per-character Weil identity holds to 4·10⁻⁷ across
entire families (161 L-functions at q = 163); the orthogonality collapse
tracks 1/(q−2) exactly when no prime power ≡ 1 (mod q) lies below X
(q = 19, 101); and when one does (173 at q = 43, 653 at q = 163) the
measured excess equals that single term's amplitude — at q = 163 the whole
family-averaged prime density is one cosine from the prime 653, rms
predicted 0.057, measured 0.054. Lemma G1's error terms, isolated in data.

Data: A. M. Odlyzko's tables of zeros (first 10⁵; 10⁴ each at zeros #10¹²,
#10²¹, #10²²), accurate to 10⁻⁸ or better — sufficient since all statistics
here depend on ordinate differences within ±50. Dirichlet zeros at q = 19
computed in-session via mpmath (Hurwitz zeta), bisection to 10⁻⁷; the
sweep families via the numpy Euler–Maclaurin engine in `dirichlet_sweep.py`.

## 8. Postscript (Aug 13): the record ladder and Part II

Since this note was first written, the family program has advanced
substantially; the full record is in `family-theorem-draft.md`,
`part2-inertia-port.md` and `gevrey-family.md` (§§4c–4j). Three
headlines:

**The record ladder.** The published unconditional benchmarks for
*simple + on the critical line* proportions in Dirichlet families
(low-lying polylog-T windows, Levinson-type via the asymptotic large
sieve) are 56% (Conrey–Iwaniec–Soundararajan, J. reine angew. Math. 2013;
58.65% with their optimal mollifier) and 60.44% (Sono,
arXiv:2105.07422). The family-averaged
Theorem E of this program reaches 2/3 ≈ 66.7% at bandwidth λ → 1 —
above the record class, as the family analogue of the source paper's
67.25% > 41% (certificate versus Levinson at equal bandwidth) — with
the declared caveats: fixed prime q rather than conductor-averaged,
unrefereed, constant-level appendices as documented.

**The Part II certificate.** At bandwidth λ ∈ [1,2] the rank–trace
certificate fed the saturated pair correlation F = min(|β|,1)
evaluates in closed form to H₂(λ) = 1 − 1/(3λ²) — *exactly* the
Özlük–CLLR Lemma 9 function, here from Sylvester inertia with no GRH
and certifying "on the line" in addition to "simple". Endpoints 2/3
and 11/12. The zero side is complete (modular theorem in
`part2-inertia-port.md`); what remains is a single prime-side
hypothesis P(λ), whose GRH-dependence we have localized exactly: the
CIS asymptotic-large-sieve contour requires the coefficient Dirichlet
series to continue to the critical line without poles, and for pure
prime weights that series is −L′/L — poles at every zero. The open
problem is precisely that pole field.

**Machine verification.** 59 Lean 4 + Mathlib theorems (58 proved,
one intentional specification sorry — the main-theorem statement),
including the M(q) mean-square identity, the support-1 closure, all
four cases of the counting lemma, the composite-q Möbius identity,
and the H₂ closed form with genuine interval integrals.
