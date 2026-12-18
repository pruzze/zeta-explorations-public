# The v2 window functional R(ψ) on our Gevrey taper

**Status:** cross-check **PASSED**; one **sharpening available** (not a correction).
**Script:** `gevrey_window_functional.py` · **Log:** `gevrey_window_functional.log`
**Date:** 15/8 · closes the PLAN box "Opportunity from v2 (diff §7)".

Nothing in `latex/` was edited. `experiment-5.4/` untouched.

---

## 1. What v2's Lemma 5.6 actually says

Verbatim from `external-review/source-paper-v2-20260811.pdf`, §5.4 (p. 11):

> **Lemma 5.6 (Window constant).** For even ψ ∈ C([−½, ½]), ψ > 0, let
>
> (5.13)  R(ψ) := [ ∫_{−½}^{½} ψ² + ∫_{−½}^{½}∫_{−½}^{½} |u−v| ψ(u)ψ(v) du dv ] / ( ∫_{−½}^{½} ψ )²
>
> Then R(ψ₀) = 4/3 and R(ψ_MT) = ½ + (1/√2)·cot(1/√2) = c_MT^{−1}.
>
> *Proof.* For ψ₀: ∫ψ₀ = 1, ∫ψ₀² = 1, ∬|u−v| = 2∫₀¹ w(1−w) dw = ⅓, so R = 4/3. For ψ_MT: the
> function G(u) := ψ(u) + ∫_{−½}^{½}|u−v|ψ(v) dv has G″ = ψ″ + 2ψ = 0 on (−½,½), hence is
> affine there, hence (being even) constant; G(0) = 1 + 2∫₀^{½} v cos(√2 v) dv = cos(1/√2) +
> (1/√2) sin(1/√2) and ∫ψ = √2 sin(1/√2), so R(ψ_MT) = G(0)/∫ψ = ½ + (1/√2)cot(1/√2) after
> integrating G ≡ G(0) against ψ. ∎

### Which ψ is it? — **ψ is the SQUARE of the window, rescaled**

This is the load-bearing reading, and it is fixed by v2's Theorem 5.7 (immediately after
Lemma 5.6), whose proof says:

> Rescaling **ϕ²(u) = ψ(u/L)** gives ‖ϕ‖₂² = L∫ψ + O(1), ‖ϕ‖₄⁴ = L∫ψ² + O(1), …

So ψ is *not* the window ϕ; **ψ = ϕ² pushed to unit support**. `ψ₀ = 1` is the indicator
window ϕ = 1_{[−L/2,L/2]}, and `ψ_MT(u) = cos(√2 u)` corresponds to
ϕ_MT(u) = cos(√2 u/L)^{1/2} — exactly v1's Theorem D window.

### How R enters the proportion constant

v2 §1.2, ingredient (P) and chain (1.2):

- (P) ‖G̃‖²_HS = (R(ψ) + o(1))·N, where R depends only on the window (Theorem 5.7 gives the
  error as O(L^{−1})).
- (1.2) N₀ˢ + o(N) ≥ rank P₁ ≥ 4 tr G̃ − 2N − ‖G̃‖²_HS = (**2 − R(ψ)** − o(1))N.
- Distinct: 2(s₁+s₂+p) ≥ (3 − R(ψ))N, so N_d ≥ ½(**3 − R(ψ)** − o(1))N.

R enters the certificate **additively, not multiplicatively**: the proportion is `2 − R`
(simple on-line) resp. `(3 − R)/2` (distinct). ψ₀ gives 2/3 and 5/6; ψ_MT gives 0.67250 and
0.83625, and v2 states this is optimal among windows by [CCLM17, Cor. 14].

### The unsigned informal note, footnote 3

`external-review/anthropic-informal-note.pdf`, footnote 3 (p. 4), states the same object:

> This is the minimizer of ψ ↦ [ ∫_ℝ ψ² + ∫_ℝdu ∫_ℝdv ψ(u)ψ(v)·|u−v| ] / (∫_ℝ ψ)² and the
> provenance of the 3/2 − (1/√2) cot(1/√2).

`3/2 − (1/√2)cot(1/√2) = 2 − R(ψ_MT) = 0.6725007…` — consistent. The note's evaluation
trick (ψ″ + 2ψ = 0 ⟹ G affine ⟹ G constant) is the one v2 uses in the proof above; we
reproduce both numbers independently below without it.

### v1's λ-parametrised ancestor — the form our draft actually uses

v1 §7.1, (7.1)/(7.3), with `a := L^{−1}∫ϕ²`, `b := L^{−1}∫ϕ⁴`, `J := 2L^{−3}∫₀^L g(y)y dy`,
`g = ϕ²⋆ϕ²`, and `ϕ²(u) = v(u/L)`:

> c_λ(v) := λ (∫v)² / [ ∫v² + λ² ∬|s−s′| v(s)v(s′) ] ,  and (7.2): (tr G̃)²/tr G̃² = [λa²/(b+λ²J)]·N.

Hence, writing m_λ(v) := 1/c_λ(v),

> **m_λ(v) = (1/λ)·∫v²/(∫v)² + λ·∬|s−s′|v v/(∫v)²**,  and  **R(ψ) = m₁(ψ)**.

At v ≡ 1 this is `m_λ(v₀) = 1/λ + λ/3` — **verbatim our draft's moment functional**
(`latex/family-theorem.tex`, `lem:diag`, and the assembly at §"Assembly and the endgame":
"Lemma diag (diagonal → (1/λ + λ/3)⟨N⟩)"), feeding `H(λ) = 2 − 1/λ − λ/3`.

**So yes — 4/3 is exactly the λ→1 value of our (1/λ + λ/3), and it is the *indicator*
value, not the optimal one.** (Note the task framing had this inverted: 4/3 is the **flat**
window; the optimum is ψ_MT at 1.32750.)

---

## 2. Our window, and what ψ is for it

`latex/family-theorem.tex` §1: ϕ is the Gevrey flat-top with the integral-of-bump ramp

    ϱ_B(x) = I_b^{−1} ∫₀ˣ h(t)h(1−t) dt,  h(t) = e^{−1/t}1_{t>0},  I_b = 7.0299·10^{−3},

support `|u| ≤ L/2`, and — critically — `lem:gevrey` and `review-package.tex` §"window facts"
fix the **absolute ramp width at w_abs = 1** ("w the ramp width, w = 1 in our normalization").
The ramp is `O(1)` wide out of a support of length `L = λl → ∞`.

In the rescaled variable the window functional therefore sees

    ψ_w(u) = ϱ_B( (½ − |u|)/w )² ,  flat = 1 on |u| ≤ ½ − w,   **w = w_abs/L = 1/L** .

Two things follow immediately: (i) `ψ = ϕ²` means the ramp enters **squared**; (ii) the
article's actual operating point is `w = 1/L → 0`, so `R → 4/3`.

### Numerical method

`gevrey_window_functional.py`. The double integral is eliminated by the identity
(integrate by parts twice, using ψ even so ∫uψ = 0), with Ψ(u) := ∫_{−½}^u ψ:

    ∬ |u−v| ψ(u)ψ(v) du dv  =  (∫ψ)²  −  2 ∫_{−½}^{½} Ψ² .

(Check: ψ ≡ 1 ⟹ 1 − 2·(1/3) = 1/3. ✓)  Everything is then one-dimensional. For the Gevrey
family this reduces further to four **w-independent** universal constants of the ramp, so the
whole sweep is closed-form in `w` (`R_gevrey`), cross-validated at 6 values of `w` against an
independent composite-Gauss–Legendre evaluation of the generic functional (`R_generic`),
agreement `≤ 8.9e−16`.

Ramp constants (composite Gauss–Legendre, 32 panels × 24 nodes; stable to **1 ulp** under
refinement to 96 panels × 40 nodes; `I_b` and `P0` confirmed by mpmath at 30 dps to 5.6e−17):

| constant | value |
|---|---|
| `I_b = ∫₀¹ h(t)h(1−t) dt` | `7.029858406609656e−03` (draft quotes 7.0299e−3 ✓) |
| `P0 = ∫₀¹ ϱ_B²` | `0.420964923426729` |
| `P1 = ∫₀¹ ϱ_B⁴` | `0.356398314072` |
| `Q̄ = ∫₀¹ Q`, `Q(t)=∫₀^t ϱ_B²` | `0.095044576720` |
| `Q₂ = ∫₀¹ Q²` | `0.025366852881` |
| sanity `∫₀¹ ϱ_B` | `0.500000000000000` (= ½, from ϱ_B(t)+ϱ_B(1−t)=1) ✓ |

### Self-tests (both to machine precision)

| ψ | computed R | target | error |
|---|---|---|---|
| ψ₀ = 1 | `1.333333333333333` | 4/3 | `2.2e−16` |
| ψ_MT = cos(√2 u) | `1.327499296320588` | ½ + 2^{−1/2}cot(2^{−1/2}) | `2.2e−16` |

and separately, v1 (7.4)'s closed form `1/c*_λ = (1 + θ tan θ)/(√2 tan θ)`, θ = λ/√2, at λ = 1
gives `1.327499296320588` — the same number to all 16 digits, so v1 (7.3)/(7.4) and v2 (5.13)
are confirmed to be the same functional. **v1's printed `1.3274992…` and `0.7532960…` and
v2's `0.67250…` are all correct** (we checked: `2 − 1.3274993 = 0.6725007`); no source-paper
arithmetic defect here.

---

## 3. Results

### 3.1 R on our Gevrey window, as a function of the rescaled ramp width

| w | R(ψ_w) | R − 4/3 | ∫ψ²/(∫ψ)² | \|u−v\| moment |
|---|---|---|---|---|
| 0.0001 | 1.33339763536731 | +6.430e−05 | 1.00010290 | 0.33329473 |
| 0.001 | 1.33397731573701 | +6.440e−04 | 1.00102998 | 0.33294734 |
| 0.005 | 1.33657472918206 | +3.241e−03 | 1.00517087 | 0.33140386 |
| 0.01 | 1.33987031970515 | +6.537e−03 | 1.01039462 | 0.32947570 |
| 0.02 | 1.34662737926363 | +1.329e−02 | 1.02100398 | 0.32562340 |
| 0.03 | 1.35361126459094 | +2.028e−02 | 1.03183468 | 0.32177659 |
| 0.05 | 1.36828788868374 | +3.496e−02 | 1.05418766 | 0.31410023 |
| 0.0625 | 1.37796223997908 | +4.463e−02 | 1.06864748 | 0.30931476 |
| 0.08 | 1.39218910770892 | +5.886e−02 | 1.08955722 | 0.30263188 |
| 0.10 | 1.40947705811397 | +7.614e−02 | 1.11445734 | 0.29501972 |
| 0.125 | 1.43273796248677 | +9.941e−02 | 1.14719235 | 0.28554561 |
| 0.15 | 1.45798052129980 | +1.246e−01 | 1.18185926 | 0.27612126 |
| 0.20 | 1.51512852091291 | +1.818e−01 | 1.25768623 | 0.25744230 |
| 0.25 | 1.58257096385297 | +2.492e−01 | 1.34353976 | 0.23903121 |
| 0.30 | 1.66236418222921 | +3.290e−01 | 1.44141269 | 0.22095149 |
| 0.35 | 1.75707308353493 | +4.237e−01 | 1.55378506 | 0.20328802 |
| 0.40 | 1.86987078108101 | +5.365e−01 | 1.68371416 | 0.18615662 |
| 0.45 | 2.00456845265352 | +6.712e−01 | 1.83484957 | 0.16971888 |
| 0.50 | 2.16535265814272 | +8.320e−01 | 2.01114702 | 0.15420563 |

Numerical error on each entry is at the `1e−14` level (closed form vs independent quadrature).

### 3.2 The Gevrey-family optimum: there is none in the interior

`R(ψ_w)` is **strictly increasing on (0, ½]** (checked on a 20 001-point grid; all forward
differences positive). The family infimum is the degenerate endpoint

    R(ψ_{0+}) = 4/3 ,   attained only in the limit w → 0.

Small-w expansion — derived analytically from the closed form and confirmed by the numerical
slope (0.6429146 at h = 1e−6 vs analytic 0.6429136):

    ∫ψ²/(∫ψ)²    = 1   + [4(1−P0) − 2(1−P1)] w + O(w²) = 1   + 1.0289369·w + O(w²)
    |u−v| moment = 1/3 − (2/3)(1−P0) w        + O(w²) = 1/3 − 0.3860234·w + O(w²)
    **R(ψ_w)     = 4/3 + κ w + O(w²),  κ = (10/3)(1−P0) − 2(1−P1) = 0.6429136**

with `1 − P0 = 0.579035077`, `1 − P1 = 0.643601686`. **Tapering strictly costs.** The two
effects work against each other (the taper *lowers* the |u−v| moment by concentrating mass,
but *raises* ∫ψ²/(∫ψ)² faster), and the second wins by ~2.7:1.

At the other end, `w = ½` (all ramp, no flat top) gives `R = 2.165 > 2`: the certificate
`2 − R` goes negative, i.e. the fully-tapered Gevrey window is useless. The family is only
viable for `w ≲ 0.3`.

### 3.3 Our article's actual window: w = 1/L

| L | w = 1/L | R | R − 4/3 | 2 − R | (3−R)/2 |
|---|---|---|---|---|---|
| 8 | 0.125 | 1.43273796 | +9.94e−02 | 0.567262 | 0.783631 |
| 10 | 0.100 | 1.40947706 | +7.61e−02 | 0.590523 | 0.795261 |
| **12.3** | 0.081301 | **1.39327949** | +5.99e−02 | 0.606721 | 0.803360 |
| 16 | 0.0625 | 1.37796224 | +4.46e−02 | 0.622038 | 0.811019 |
| 20 | 0.050 | 1.36828789 | +3.50e−02 | 0.631712 | 0.815856 |
| 30 | 0.033333 | 1.35599084 | +2.27e−02 | 0.644009 | 0.822005 |
| 50 | 0.020 | 1.34662738 | +1.33e−02 | 0.653373 | 0.826686 |
| 100 | 0.010 | 1.33987032 | +6.54e−03 | 0.660130 | 0.830065 |
| 10³ | 0.001 | 1.33397732 | +6.44e−04 | 0.666023 | 0.833011 |
| 10⁴ | 10⁻⁴ | 1.33339764 | +6.43e−05 | 0.666602 | 0.833301 |
| 10⁶ | 10⁻⁶ | 1.33333398 | +6.43e−07 | 0.666666 | 0.833333 |

`L = 12.3` is an illustrative "small-q" point: `q = 10⁶`, `ε₀ = 1` ⟹ `T = (log q)³ ≈ 2.6·10³`,
`l = log(qT/2π) ≈ 19.9`, `λ = 1 − 1/log log q ≈ 0.619`, `L = λl ≈ 12.3`. It is *not*
asymptotic; it only illustrates how slowly `O(1/L)` decays in practice.

**Headline:**

> **R(our window) = 4/3 + 0.6429136/L + O(1/L²) = 4/3 + O(1/log q).**

Since `L = λl` and `l = log(qT/2π) ≍ log q`, while the theorem's declared error is
`O(1/log log q)`, the window's entire deviation from the flat value sits **two log-levels
below** the stated rate. It is invisible at the theorem's precision.

---

## 4. Analysis: does R map onto our H(λ)?

**Yes, exactly, and the mapping is the λ = 1 slice of v1's (7.3).**

| our draft | v1/v2 functional |
|---|---|
| `b` in `lem:diag`'s `(b + λ²J)` | `L^{−1}∫ϕ⁴` = `∫ψ²` (rescaled) |
| `J` | `2L^{−3}∫₀^L g y dy` = `∬\|s−s′\|ψψ` |
| `a` | `L^{−1}∫ϕ²` = `∫ψ` |
| `m(λ) = 1/λ + λ/3` | `m_λ(ψ) = (b + λ²J)/(λa²)`, evaluated at ψ ≡ 1 |
| `H(λ) = 2 − 1/λ − λ/3` | `2 − m_λ(ψ)`; at λ = 1, `2 − R(ψ)` |
| `4/3` at λ → 1 | `R(ψ₀) = 4/3` ✓ |

So **4/3 does correspond to the λ/3-coefficient in (1/λ + λ/3)** — more precisely, `1/λ` is
the `∫ψ²/(∫ψ)² = 1` term and `λ/3` is the `|u−v|` moment `= 1/3`; their sum at λ = 1 is 4/3.

**The cost is additive, not a factor.** The certificate is `2 − R`, so a window change shifts
the proportion by `−ΔR`; there is no `R/(4/3)` multiplier anywhere.

λ-parametrised comparison (`m_λ` for the three windows, and the resulting `H`):

| λ | `1/λ + λ/3` (draft) | `m_λ(ours, L=12.3)` | `m_λ` optimum `1/c*_λ` | `H = 2 − m` | `H* = 2 − m*` |
|---|---|---|---|---|---|
| 0.90 | 1.4111111 | 1.4843041 | 1.4068983 | 0.588889 | 0.593102 |
| 0.95 | 1.3692982 | 1.4356013 | 1.3643207 | 0.630702 | 0.635679 |
| 0.99 | 1.3401010 | 1.4012798 | 1.3344459 | 0.659899 | 0.665554 |
| 1.00 | 1.3333333 | 1.3932795 | 1.3274993 | 0.666667 | 0.672501 |

(the `m_λ(ours)` column is at the *finite* illustrative `L = 12.3`; asymptotically it
coincides with the draft column to `O(1/L)`.)

### 4.1 Is our `lem:diag` coefficient derived from OUR window correctly?

**Yes — and R is therefore a cross-check only.** Reading `lem:diag` and its proof
(`latex/family-theorem.tex` ll. 696–721):

> "…Montgomery's second-moment main term, `Λ(n)²/n` against the autocorrelation
> `g = ϕ²⋆ϕ²`, yielding `(b + λ²J)⟨N⟩(1+o(1))` and hence the moment functional
> `m(λ) = 1/λ + λ/3` after normalization."

The proof carries the **general** `(b + λ²J)` shape — i.e. the window-dependent constants
`b`, `J` of v1 (7.1) for *our* ϕ — and only then evaluates. `∫ψ²` and the `|u−v|` moment enter
exactly where they should: `b` is the `∫ϕ⁴` diagonal weight, `λ²J` is the `y`-moment of the
autocorrelation `g = ϕ²⋆ϕ²`, which is the `∬|u−v|ψψ` term after rescaling. There is no place
where a flat-window value is substituted for a Gevrey one behind the reader's back; the final
evaluation `= 1/λ + λ/3` is a limit statement about our own window, and the computation above
certifies it with the explicit rate

    b/a² = 1 + 1.0289369/L + O(L^{−2}),   J/a² = 1/3 − 0.3860234/L + O(L^{−2}).

**Verdict on the article: no discrepancy. Nothing is silently assuming the flat window.**
The only hygiene observation is cosmetic: `lem:diag` says "hence `m(λ) = 1/λ + λ/3` after
normalization" without naming the `O(1/L)`. v1's own Theorem D is explicit about the same
point ("Its constants (7.1) differ from those of v₁* by `O(1/L)`"). If a referee asks, the
one-line answer is now available in closed form (κ = 0.6429136). **No tex edit made or needed.**

### 4.2 How close is our window to optimal?

Two different comparisons, and they must not be conflated:

1. **Against the flat window** (the value our draft uses): our cost is `+0.6429136/L`, i.e.
   `+6.4e−4` at `L = 10³`, `→ 0`. **Free, asymptotically.** The taper is not a luxury — it is
   what buys the Gevrey strip bound (`lem:gevrey`, `e^{−(2/3)√(w|r|)}`) and the tail
   `Corollary 3.5`; the sharp flat-top has no such transform decay. So we get the tail control
   for zero asymptotic cost in the window constant. That is the real content of this exercise.

2. **Against the true optimum ψ_MT**: `R(ψ_MT) = 1.3274993` vs our limiting `4/3 = 1.3333333`.

   | | ours (limit) | optimal | loss |
   |---|---|---|---|
   | `R` | 1.3333333 | 1.3274993 | +0.0058341 (+0.44 % of R) |
   | simple on-line `2 − R` | 0.6666667 | 0.6725007 | −0.0058341 (−0.87 %) |
   | distinct `(3 − R)/2` | 0.8333333 | 0.8362504 | −0.0029170 (−0.35 %) |

   This loss is **permanent** — it does not vanish with L. It is the price of a *flat*
   profile, not of the taper.

---

## 5. The sharpening that is available (and its cost)

Because `ψ = ϕ²`, the optimal profile is `ϕ(u) = cos(√2 λ u/L)^{1/2}` — and v1's Theorem D
already does exactly this for ζ, mollified at the ends by the same fixed-width ramp:

> "Take λ = 1 and the window `ϕ(u) := cos(√2 u/l)^{1/2} ϱ(L/2−|u|)` (the optimal profile,
> mollified at the ends by the fixed-width ramp of §2.2) … Its constants (7.1) differ from
> those of v₁* by `O(1/L)`."

We verified numerically that **our** ramp does the same job, i.e. that mollifying the MT
profile with `ϱ_B` (not v1's `ϱ`) still converges to the optimum:

| w = 1/L | R(cos(√2 u)·ϱ_B((½−\|u\|)/w)²) | R − R(ψ_MT) | 2 − R |
|---|---|---|---|
| 0.081301 | 1.39230788 | +6.48e−02 | 0.607692 |
| 0.050 | 1.36547869 | +3.80e−02 | 0.634521 |
| 0.020 | 1.34201702 | +1.45e−02 | 0.657983 |
| 0.010 | 1.33465047 | +7.15e−03 | 0.665350 |
| 0.001 | 1.32820491 | +7.06e−04 | 0.671795 |

`R → R(ψ_MT) = 1.3274993` as `w = 1/L → 0`, with the same `O(1/L)` rate. In the family
setting the λ-generalised optimum is v1 (7.4), `v*_λ(s) = cos(√2 λ s)`,
`m*(λ) = (1 + θ tan θ)/(√2 tan θ)`, `θ = λ/√2` — the `H*` column of §4's table.

**So the article's `2/3` and `5/6` could become `0.67250…` and `0.83625…`** (as λ(q) → 1),
by swapping the flat top for the MT profile under the same Gevrey ramp.

**What it would cost.** This is a real edit, not a free relabel:

- Appendix A's Gevrey-2 constants are proved for `ϱ_B` alone (`‖ϱ_B^{(k+1)}‖ ≤ I_b^{−1}(k+1)(k!)²9^k`,
  via the exact Leibniz evaluation). For `cos(√2 λ u/L)^{1/2}·ϱ_B` one needs Leibniz over the
  product; the cosine factor is analytic and bounded below by `cos(1/√2) = 0.7602 > 0` on the
  support, so this is routine but must be redone — `C_ϱ` changes.
- `lem:gevrey`'s `C_ϱ = 2e^{9/2}/I_b` and `c_ϱ = 2/3`, and hence `lem:tail`/`cor:tail`'s
  `D_0 ≍ l²`, would need re-derivation with the new constant. `c_ϱ` should survive (the
  stretched-exponential shape comes from `ϱ_B`), only `C_ϱ` moves, and `C_ϱ` enters the tail
  only inside `(log q)^{−K}`-for-every-K, so nothing downstream is tight.
- `lem:diag` needs `b`, `J` evaluated at `v*_λ` instead of `1` — which is exactly the number
  this note computes.
- **Everything else is untouched**: v1 §7.1 opens with "Nothing in Sections 4–5 used that ϕ is
  flat-topped, only: ϕ ∈ C²_c even, 0 ≤ ϕ ≤ 1, supp ϕ = [−L/2, L/2], ϕ nonincreasing in |u|
  (so ‖ϕ′‖₁ ≤ 2, ‖(ϕ²)′‖₁ ≤ 2), and ‖ϕ″‖₁, ‖(ϕ²)″‖₁ ≪ 1." The MT×ϱ_B window satisfies all
  five. Our congruence off-diagonal, the freestanding L² lemma and the inertia argument do not
  see the profile at all.

**Recommendation:** log as a *deliberate* deferral, not an oversight. The draft's declared
theorem is `2/3`/`5/6` and matches the source paper's headline; upgrading to `0.6725`/`0.83625`
buys +0.87 % / +0.35 % at the price of redoing Appendix A for a product window. Worth doing
only if a referee asks for the optimal constant, or as a "Remark (optimal window)" citing v2
Lemma 5.6 + v1 (7.4) and stating the constants without redoing Appendix A.

---

## 6. Verdict

**CROSS-CHECK PASSED.**

1. v2's Lemma 5.6 functional `R(ψ)` is the λ = 1 slice of v1's (7.3); our
   `m(λ) = 1/λ + λ/3` is exactly `m_λ` at the indicator window, and `4/3` is precisely its
   λ → 1 value. The mapping the PLAN box asked about **holds**.
2. Our `lem:diag` derives the coefficient from the **general** `(b + λ²J)` shape for our own
   window and evaluates in the limit; the evaluation is correct with rate
   `R = 4/3 + 0.6429136/L + O(L^{−2})`, which is `O(1/log q)` and therefore two log-levels
   below the theorem's declared `O(1/log log q)`. **No constant in the article silently
   assumes a window it is not entitled to. R is a cross-check only.**
3. No Gevrey-family optimum exists: `R(ψ_w)` is strictly increasing on `(0, ½]`, so the taper
   can only cost, and at the article's `w = 1/L` it costs `O(1/L)` — i.e. the Gevrey tail
   control is asymptotically **free** in the window constant. That is the positive finding.
4. A genuine **sharpening is available** (flat → Montgomery–Taylor profile under the same
   `ϱ_B` ramp): `2/3 → 0.6725007`, `5/6 → 0.8362504`, verified numerically to converge at
   `O(1/L)`. It requires redoing Appendix A's Gevrey constants for a product window. Deferred
   by choice, now documented.

Side observations recorded while checking:

- v1 (7.4)'s `1.3274992…`/`0.7532960…` and v2's `0.67250…` are **all arithmetically correct**
  (`½ + 2^{−1/2}cot(2^{−1/2}) = 1.327499296320588`). No defect found.
- v2's `ψ` is `ϕ²` rescaled, **not** the window — anyone porting Lemma 5.6 without reading the
  proof of Theorem 5.7 will square the wrong object and get the wrong constant. Worth a
  sentence if we ever cite Lemma 5.6.
- The task framing "their optimal window ψ₀, R(ψ₀) = 4/3" is inverted: `ψ₀` is the **indicator**
  (the non-optimal baseline); the optimum is `ψ_MT` at `1.3274993`.
