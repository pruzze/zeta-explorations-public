# TASK BRIEF — The Lemma 5.4 majorant matching

**This document is self-contained.** Everything you need is reproduced below,
verbatim from the two sources. Do not look for, open, or rely on any other
file, repository, paper, or web resource. If a symbol is not defined here,
say so explicitly in your write-up rather than guessing at it from outside
knowledge.

There are two documents involved, and this brief quotes both:

* **[SOURCE]** — a paper on zeros of the Riemann zeta function on the
  critical line (single function, no characters). Its §5 contains
  **Lemma 5.4 (End effects)**, which is the lemma to be re-examined. All
  equation numbers of the form `(2.x)`, `(5.x)` and all lemma numbers of the
  form `Lemma 5.x`, `Proposition 5.x`, `Lemma 2.2` refer to [SOURCE].
* **[ARTICLE]** — a separate manuscript that *imports* [SOURCE]'s §5
  machinery into a **family** of Dirichlet L-functions L(s, χ), χ mod q,
  and averages over the family. Its Appendices B.2, B.5, B.6 and its
  reduction step (R2) are quoted below. All references of the form
  `Appendix B.n`, `Lemma F`, `(R1)`–`(R6)`, `Lemma (Gevrey strip bound)`,
  `Corollary (tail)` refer to [ARTICLE].

---

## 1. THE TASK

[SOURCE]'s Lemma 5.4 bounds the two "end effects" `E₁` and `E₂` that arise
when a lattice-kernel double integral over `ℝ²` is replaced by the main-term
double integral over `I × I`. Its proof uses, as one of exactly two inputs,
a **constant pointwise hypothesis**

> `|ν(τ)| ≤ B` on `I`, hence `|ν(τ)ν(τ′)| ≤ B²`, with `B := l + 4√X`
> (its (5.4)),

and this is fatal in [ARTICLE]'s family setting, because per character
`√X = (qT)^{λ/2}` is a positive power of `q`.

[ARTICLE] proposes to replace that hypothesis by a **function-valued
majorant**: since `E₁` and `E₂` are bilinear in `(ν, ν′)`, one runs them on
the family-averaged kernel

```
W(τ, τ′) := avg_χ [ ν_χ(τ) ν_χ(τ′) ],        avg_χ := (q−2)^{-1} Σ_{χ ≠ χ₀},
```

for which Cauchy–Schwarz over the family gives

```
|W(τ, τ′)| ≤ B̄(τ) B̄(τ′),        B̄(τ)² := avg_χ ν_χ(τ)²,
```

with (Lemma F(iv), quoted in full in §5.4 below)

```
B̄(τ) ≪ ℓ + log(2 + |τ|/T),     i.e.   B̄(τ)² ≪ (ℓ + log(2 + |τ|/T))².
```

**Your task is to verify — or to refute — that Lemma 5.4's proof survives
this substitution with exactly the bookkeeping [ARTICLE] claims.** The
claimed bookkeeping, in [ARTICLE]'s own words (quoted verbatim in §5.5), is:

* **(T1)** `E₁ + E₂ ≪ L³ ℓ² · (log-factors)`;
* **(T2)** the main term against which this is measured is `≍ L² T ℓ`;
* **(T3)** hence the relative error is `≍ L ℓ / T ≍ ℓ²/T = (log q)^{−ε₀} = o(1)`,
  for every fixed `ε₀ > 0`, under `T = (log q)^{2+ε₀}`.

Because the substituted majorant is **not** uniform on `ℝ²` (`B̄` grows
logarithmically in `|τ|`), the envelope integrals that Lemma 5.4's proof
performs against a constant `B²` must now be performed against a growing
weight. [ARTICLE] states that "the growth is absorbed by the
stretched-exponential envelope"; whether the resulting integrals converge
**with the claimed size** is precisely what is to be checked.

### 1.1 Explicit requirements on the verification

These are non-negotiable requirements on your output. They come from an
external reviewer of [ARTICLE].

1. **Line by line.** Walk Lemma 5.4's proof in the order it is written, and
   for each displayed inequality state whether it survives the substitution
   unchanged, survives in modified form (give the modified form), or fails
   (say exactly why). Do not summarize.
2. **No such phrase as "log-factors".** [ARTICLE]'s claim (T1) contains the
   placeholder `(log-factors)`. Your write-up must **eliminate it**: every
   logarithmic loss occurring anywhere in the derivation must be **named**
   (which step produces it, and against which quantity — `log L`, `log ℓ`,
   `log T`, `log log q`, `Ψ₀`, …) and **bounded** by an explicit expression
   in `L`, `ℓ`, `T`, `q`. The final bound must have no unnamed logarithm.
3. **Every `ε₀ > 0`.** (T3) must be verified for **every** fixed `ε₀ > 0`,
   not merely for large `ε₀` or for a convenient range. In particular you
   must confirm that no **positive power of `log q`** survives hidden inside
   the error/main ratio. Since `ℓ ≍ log q` and `T = (log q)^{2+ε₀}`, a ratio
   of the form `ℓ^{2+δ}/T` with `δ > 0` would **fail** for `ε₀ ≤ δ`; a ratio
   `ℓ² (log ℓ)^c / T` is `o(1)` for every `ε₀ > 0`. State which case you are
   in, with the exponent written out.
4. **Every interchange justified.** Every exchange of a sum with an integral,
   every exchange of the family average with an integral, every splitting of
   a region of integration, and every use of Fubini/Tonelli must be
   accompanied by the absolute-convergence statement that licenses it, with
   the majorant exhibited.
5. **Final inequality with explicit exponents.** The write-up must terminate
   in a single displayed inequality of the form

   ```
   |E₁| + |E₂|  ≤  C · L^{α} ℓ^{β} (log L)^{γ} (log ℓ)^{δ} · (…)
   ```

   with every exponent `α, β, γ, δ, …` a written number (or a written
   expression in `λ`, `ε₀`), followed by the explicit ratio against the main
   term and the explicit verification of `o(1)`. "Up to log factors" is not
   an acceptable ending.
6. **Both `E₁` and `E₂`.** They are bounded by different arguments in
   Lemma 5.4 and must be treated separately.

### 1.2 What counts as success and what counts as failure

Either outcome is an acceptable deliverable. An honest, precisely localized
failure report is worth exactly as much as a successful derivation, and is
strictly more valuable than a derivation that papers over a step.

* **CLOSES** — you produce the complete line-by-line derivation ending in a
  final display satisfying requirement 5, and (T1)–(T3) hold as claimed (or
  hold with exponents you have corrected, in which case state the correction
  explicitly and re-verify (T3) with the corrected exponents).
* **FAILS** — you identify the exact step that does not close: which display
  in Lemma 5.4's proof, which integral, which quantity blows up or fails to
  converge, and what the true size is instead. A failure report must be as
  precise as a proof: name the step, exhibit the offending quantity, and give
  its actual order of magnitude.

---

## 2. GROUND RULES

1. **Work only from this brief.** No repository exploration, no web search,
   no consultation of the underlying papers. Standard analytic number theory
   (Stirling, Mertens, partial summation, Cauchy–Schwarz, Minkowski, Fubini,
   Poisson summation, elementary estimates on `Γ′/Γ`) is assumed known and
   may be used freely. Anything else must be proved inline.
2. **Produce either a complete line-by-line derivation or an honest failure
   report** identifying exactly which step does not close. Do not produce a
   partial derivation presented as complete.
3. **Every logarithmic factor must be named.** See requirement 2 above.
4. **Every interchange must be justified.** See requirement 4 above.
5. **Your final section must be headed `VERDICT`** and must state either
   `VERDICT: CLOSES` (followed by the final display) or `VERDICT: FAILS`
   (followed by the obstruction, precisely located).
6. **Include a self-assessed confidence** (a percentage or a clearly defined
   qualitative scale, with one sentence saying what would move it) **and a
   list of the three weakest steps** in your own argument — the three places
   where you are least certain the reasoning is correct, each with one
   sentence on why.
7. **Write the entire output to the single file the runner names.** No other
   files. No edits to any existing file. No repository changes of any kind.
   Everything — derivation, verdict, confidence, weakest steps — goes in
   that one file.
8. If you find that a quantity you need is genuinely not determined by the
   material in this brief, **say so explicitly** and state what the missing
   quantity is, rather than inventing a value. Then, if possible, carry the
   quantity symbolically and complete the derivation in terms of it.

---

## 3. NOTATION — READ THIS FIRST

### 3.1 A notation collision you must keep straight

The two documents both use the letter `l`, for **different** quantities.

| symbol | in [SOURCE] | in [ARTICLE] |
| --- | --- | --- |
| `l` (written `ℓ` in this brief when unambiguous) | `l := log(T/2π)` | `l := log(qT/2π)` |
| `ℓ₁` | `ℓ₁ := l + 2 log 2 − 1` | not used |
| `L` | `L := λ l`, `0 < λ ≤ 1` fixed | `L := λ(q) l`, `λ(q) := 1 − 1/log log q` |
| `X` | `X := e^L = (T/2π)^λ` | `X := e^L` |
| `T` | a large free parameter, `T → ∞` | `T := (log q)^{2+ε₀}`, `ε₀ > 0` fixed |

Inside every **verbatim** block below the symbols mean whatever they mean in
that source. Outside the verbatim blocks this brief writes `ℓ` for
[ARTICLE]'s `l = log(qT/2π)`, which is the one appearing in the target
claims (T1)–(T3). Note `ℓ ≍ log q` under `T = (log q)^{2+ε₀}`:

```
ℓ = log(qT/2π) = log q + (2+ε₀) log log q − log 2π = (1 + o(1)) log q.
```

Keeping this straight is part of the task; a bound that is `o(1)` for
[SOURCE]'s `l` need not be `o(1)` for [ARTICLE]'s `ℓ`, and vice versa.

Two further collisions of letters, both of which appear in verbatim blocks
below and neither of which is a mathematical relation:

* **`h`.** In [SOURCE] (2.19), `h := 2π/L` is the **lattice spacing**. In
  [ARTICLE]'s Setup, `h(t) := e^{−1/t} 1_{t>0}` is the **bump function**
  building the ramp `ϱ_B`. Also, in [SOURCE] §2.1, `h_f := f̂` denotes the
  transform attached to a test function `f`. Three unrelated uses.
* **`ψ`.** Throughout Lemma 5.4 and (2.17), `ψ(r)` is the **envelope** of
  `φ̂`. In the one sentence of [ARTICLE] B.3 Step 6 quoted in §5.3 below,
  `ψ(¼ + κ/2 + iτ/2)` is the **digamma function**. Nowhere else.
* **`W`.** In [SOURCE] (2.2), `W(f, g)` is the **Weil Hermitian form**. In
  [ARTICLE] B.6 and in this brief's §1, `W(τ, τ′) := avg_χ[ν_χ(τ)ν_χ(τ′)]`
  is the **averaged density kernel**. Unrelated.
* **`c_ϱ`.** In [SOURCE] (2.13), `c_ϱ := 4‖ϱ′‖_∞ + 4‖ϱ″‖₁ ≥ 4` is the
  **constant in the `r^{−2}` branch of the envelope** (2.17), and it is what
  appears throughout Lemma 5.4's proof. In [ARTICLE]'s Lemma (tail) and
  Appendix A the symbol `c_ϱ = 2/3` is the **exponent constant in the
  stretched exponential** `e^{−2 c_ϱ √(w|r|)}`. These are two different
  quantities with the same name; do not substitute one for the other. This
  brief keeps each verbatim; when you use one, say which.

### 3.2 The [SOURCE] setting (single ζ)

Verbatim from [SOURCE] §1.8 (Notation):

> `T` is large; `l := log(T/2π)`; `ℓ₁ := l + 2 log 2 − 1`, so that
> `N(T, 2T) = T ℓ₁/2π + O(l)`; `0 < λ ≤ 1` is fixed, `L := λl`,
> `X := e^L = (T/2π)^λ`; `λ₁ := L/ℓ₁ = λ + O(1/l)`. `I := [T, 2T]`. `Λ` is
> von Mangoldt's function, `a_n := Λ(n) n^{−1/2}`, `y_n := log n`; sums over
> `n, m` are over prime powers `≤ X` unless indicated. Fourier transforms are
> `f̂(τ) := ∫_ℝ f(u) e^{iτu} du`, so that `∫ f ḡ = (1/2π) ∫ f̂ conj(ĝ)` and
> `conj(f * g) = f̂ ĝ`. For a zero `ρ` we write `γ_ρ = (ρ − ½)/i`, so that
> `ρ = ½ + i γ_ρ`, `|Im γ_ρ| < ½`, and `γ_ρ ∈ ℝ` iff `β = ½`. `A ≪ B` and
> `A = O(B)` mean `|A| ≤ cB`; unless said otherwise implied constants are
> absolute or depend only on the fixed profile `ϱ` of §2.2.

and (1.2):

```
(1.2)    N(T, 2T) = (T/2π)(l + 2 log 2 − 1) + O(log T).
```

`T₀` (also written `T₀(λ)`) denotes an unspecified threshold: all statements
in §5 hold "for `T ≥ T₀`". It is not given a numerical value in [SOURCE].

### 3.3 The [ARTICLE] setting (family of Dirichlet L-functions)

Verbatim from [ARTICLE] §"Setup and statement":

> Let `q` be prime, `q → ∞`; all `q − 2` non-principal characters `χ` mod `q`
> are primitive. Fix `ε₀ > 0` and put
> ```
> T := (log q)^{2+ε₀},   l := log(qT/2π),   λ = λ(q) := 1 − 1/(log log q),
> L := λ l,   X := e^L.
> ```
> Window `I := (T, 2T]` with margins `D₀ ≍ l²` (Corollary (tail)); Gabor
> lattice `τ_k = T + 2πk/L`, `0 ≤ k < d = ⌊LT/2π⌋`. The window function `φ`
> is the Gevrey flat-top with the *integral-of-bump* ramp
> ```
> ϱ_B(x) := I_b^{−1} ∫₀^x h(t) h(1−t) dt,   h(t) := e^{−1/t} 1_{t>0},
> I_b = 7.0299·10^{−3},
> ```
> chosen so that the Gevrey-2 constants of Appendix A are provable by
> Cauchy's formula and the Leibniz rule alone. For each `χ` let `G_χ` be the
> `d × d` Gram matrix of the Weil Hermitian form against the lattice states
> `f_k = φ(u) e^{−i τ_k u}`, and `Ĝ_χ := G_χ/(aL²)`, `a := L^{−1} ∫ φ²`.
> […] `I′ := (T − D₀, 2T + D₀]` […]

Verbatim from [ARTICLE], Corollary (tail):

> With `D₀ = (3λ/8)²(1 + ε₀/4)² l²` the tail is `O((log q)^{−K})` for every
> `K`, and `D₀ l = o(T l)` precisely because `T = (log q)^{2+ε₀}`.

Verbatim from [ARTICLE], Lemma (averaged trace), the decomposition of `ν`:

> `ν_{X,χ} = μ_{κ(χ)} + P_{X,χ}` splits into the archimedean density `μ_κ`
> (digamma terms; no pole since `χ ≠ χ₀`) and the prime part
> `dP_{X,χ}(τ) = −(1/2π) Σ_n (Λ(n)/√n)(χ(n) n^{−iτ} + conj(χ)(n) n^{iτ}) ŵ`-weighted,
> supported on `n ≤ X` by the bandwidth of `φ`.

Here `κ(χ) ∈ {0, 1}` is the parity of `χ` (`κ = 0` for even, `κ = 1` for
odd), and `μ_κ` is the corresponding archimedean density; the conductor
enters `μ_κ` only as the additive constant `log(q/π)`. There is **no** `Π_X`
term in the family setting (no pole, since `χ ≠ χ₀`). Explicit bounds on
`μ_κ` are given in Lemma F(iv) below, quoted in §5.4.

Verbatim from [ARTICLE] Appendix B.1, on how to read `ν`:

> (a) `ν_{X,χ}` is a real-valued real-analytic *function*, not a
> zero-counting measure; the differential notation `dν_{X,χ}(τ)`,
> `dP_{X,χ}(τ)` in Lemma (averaged trace) is shorthand for
> `ν_{X,χ}(τ) dτ`, and `ν_χ(τ)²` is an honest pointwise square — no smoothed
> surrogate is needed and none is introduced. (b) There is no smoothing
> weight on the prime sum: the sharp cutoff `n ≤ X = e^L` is *exact*, not an
> approximation, because `supp φ ⊂ [−L/2, L/2]` forces the Weil kernel to be
> supported in `[−L, L]`, so every `n > X` simply does not occur. The Gevrey
> object of this paper is the window `φ`, which enters `K` and the envelope
> `ψ`, not the Dirichlet polynomial. Finally `ν` is unnormalised: `B̄` lives
> on the same scale as the per-character bound `|ν_χ| ≤ B ≈ l + 4√X` of (R2).

---

## 4. VERBATIM MATERIAL FROM [SOURCE]

*Transcription conventions in the blocks below:* `conj(z)` denotes complex
conjugation (an overline in the original); `f̂` and `\widehat{f}` both denote
the Fourier transform `f̂(τ) = ∫ f(u) e^{iτu} du` of §3.2; `(x)_+ :=
max(x, 0)`; `log⁺ x := max(log x, 0)`; `C(k,j)` is the binomial coefficient;
`Σ_{k ∉ [0,d)}` means the sum over `k ∈ ℤ \ [0, d)`. Everything else is as in
the original.

### 4.0 The Weil Hermitian form and the explicit formula (§2.1)

Needed only to read (2.20) and (5.6); no step of Lemma 5.4 re-opens it.

> **2.1. Weil's Hermitian form.** For `f ∈ C²_c(ℝ)` put
> `h_f(z) := f̂(z) = ∫ f(u) e^{izu} du`, an entire function with
> ```
> (2.1)   |h_f(x + iy)| ≤ e^{|y| Λ_f} min(‖f‖₁, ‖f″‖₁ |x + iy|^{−2}),
>         supp f ⊂ [−Λ_f, Λ_f],
> ```
> by two integrations by parts (`h_f(z) = (iz)^{−2} ∫ f″(u) e^{izu} du` and
> `|e^{izu}| = e^{−yu} ≤ e^{|y|Λ_f}` on `supp f`). Since
> `Σ_ρ m_ρ |γ_ρ|^{−2} < ∞` and `|Im γ_ρ| < ½`, the series
> ```
> (2.2)   W(f, g) := Σ_ρ m_ρ h_f(γ_ρ) conj(h_g(conj(γ_ρ)))   (f, g ∈ C²_c(ℝ))
> ```
> converges absolutely; here and below `Σ_ρ` runs over the *distinct*
> nontrivial zeros (of either sign of `γ`) and the multiplicity is written
> explicitly. The multiset `{(γ_ρ, m_ρ)}` is invariant under `γ ↦ γ̄` […] and
> under `γ ↦ −γ`. The first symmetry shows that `W` is Hermitian:
> `conj(W(g, f)) = W(f, g)`.

> **Proposition 2.1 (Explicit formula, spectral form).** Let `f, g ∈ C²_c(ℝ)`
> with `supp f, supp g ⊂ [−L/2, L/2]`. Then
> ```
> (2.7)   W(f, g) = ∫_ℝ h_f(τ) conj(h_g(τ)) ν_X(τ) dτ,     X = e^L.
> ```

### 4.1 The densities (§2.1)

```
(2.3)   μ(τ) := (1/2π) Re (Γ′/Γ)(¼ + iτ/2) − (log π)/(2π),

(2.4)   Π_X(τ) := 1/(2π(¼ + τ²)) + (1/π) Re (X^s − 1)/s,

(2.5)   P_X(τ) := −(1/π) Σ_{n ≤ X} (Λ(n)/√n) cos(τ log n),

(2.6)   ν_X := μ + Π_X + P_X,
```

with `s := ½ + iτ`, `X = e^L > 1`.

> We record the elementary facts
> ```
>         μ is even, smooth, increasing in |τ|,   μ ≥ μ(0) > −1,
>
> (2.8)   μ(τ) = (1/2π) log(|τ|/2π) + O(τ^{−2}),   μ′(τ) ≪ |τ|^{−1}   (|τ| ≥ 1);
>
> (2.9)   |Π_X(τ)| ≤ 3√X/(1 + |τ|);   |P_X(τ)| ≤ (1/π) Σ_{n ≤ X} Λ(n)/√n ≪ √X;
>
> (2.10)  ∫_T^{2T} μ(τ) dτ = T ℓ₁/2π + O(1/T) = N(T, 2T) + O(l),
>         ∫_T^{2T} μ(τ)² dτ = (T ℓ₁²/4π²)(1 + O(l^{−2})).
> ```
> ((2.8) is Stirling's formula and `Re (Γ′/Γ)(σ + it) = −γ_E + Σ_{n≥0}(1/(n+1) − (n+σ)/((n+σ)²+t²))`;
> (2.10) follows from (2.8), (1.2) and `∫_T^{2T} log²(τ/2π) dτ = T(ℓ₁² + 1 − 2 log² 2)`.)

### 4.2 The test family, the taper, the envelope `ψ` (§2.2)

> The pair-correlation scale `1/log T` enters through the *support* of the
> window, not the argument of `h_f` in (2.2): we take
> `supp φ = [−L/2, L/2]` with `L = λl`, so that only prime powers
> `n ≤ X = e^L = (T/2π)^λ` enter (2.7) and `φ̂` resolves at width `∼ 1/L`
> (see (2.17); in the sharp-cutoff case `φ = 1_{[−L/2, L/2]}`,
> `φ̂(r) = 2 sin(Lr/2)/r`, cf. the remark after Lemma 2.2). […]
>
> Fix once and for all a nondecreasing function `ϱ ∈ C³(ℝ)` with `ϱ = 0` on
> `(−∞, 0]` and `ϱ = 1` on `[1, ∞)`, and a *ramp width* `w` with
> ```
> (2.11)   1 ≤ w ≤ L/8.
> ```
> (The reader loses nothing by taking `w = 1`; we keep `w` free because the
> numerical illustrations of §8 use ramps proportional to `L`.) Define the
> taper
> ```
> (2.12)   φ(u) := ϱ((L/2 − |u|)/w),   u ∈ ℝ.
> ```
> Then `φ ∈ C³_c(ℝ)` is even, `0 ≤ φ ≤ 1`, `supp φ = [−L/2, L/2]`, `φ = 1` on
> `[−L/2 + w, L/2 − w]`, and
> ```
> (2.13)   ‖φ′‖₁ = 2,  ‖φ′‖_∞ = ‖ϱ′‖_∞/w,  ‖φ″‖₁ = 2‖ϱ″‖₁/w,
>          ‖(φ²)′‖₁ = 2,  ‖(φ²)″‖₁ ≤ c_ϱ/w,
> ```
> where `c_ϱ := 4‖ϱ′‖_∞ + 4‖ϱ″‖₁  (≥ 4)`. Put
> ```
> (2.14)   a := (1/L) ∫ φ²,   b := (1/L) ∫ φ⁴,   1 − 2w/L ≤ b ≤ a ≤ 1,
> ```
> and let
> ```
> (2.15)   Φ := \widehat{φ²},   g := φ² ⋆ φ²,   A_φ := φ ⋆ φ,
>          (v ⋆ v)(y) := ∫ v(u) v(u+y) du.
> ```
>
> Thus `φ̂` and `Φ` are real, even, entire; `φ̂(0) ≤ L`, `Φ(0) = aL`;
> `φ̂² = \widehat{A_φ}` and `Φ² = ĝ` on `ℝ`; `∫_ℝ Φ² = 2π g(0) = 2π b L`;
> `g` and `A_φ` are even, and since
> `1_{[−L/2+w, L/2−w]} ≤ φ² ≤ φ ≤ 1_{[−L/2, L/2]}`,
> ```
> (2.16)   (L − 2w − |y|)_+  ≤  g(y)  ≤  A_φ(y)  ≤  (L − |y|)_+ .
> ```
> Integrating by parts and using (2.13),
> ```
> (2.17)   max(|φ̂(r)|, |Φ(r)|)  ≤  ψ(r) := min(L, 2/|r|, c_ϱ/(w r²))   (r ∈ ℝ),
> ```
> and a direct computation (split at `|r| = 2/L` and `|r| = c_ϱ/2w`; note
> `c_ϱ L/4w ≥ 1` by (2.11)) gives
> ```
> (2.18)   Ψ₀ := ∫₀^∞ ψ(r) dr = 4 + 2 log(c_ϱ L/4w) ≪ log L,
>          ∫ ψ(r)² |r| dr = 8 + 8 log(c_ϱ L/4w) ≪ log L,
>          ∫_ℝ ψ² ≤ 8L.
> ```
> Let `h := 2π/L`, `d := ⌊T/h⌋ = ⌊LT/2π⌋`, and
> ```
> (2.19)   τ_k := T + kh  (k ∈ ℤ),   f_k(u) := φ(u) e^{−i τ_k u}  (0 ≤ k < d),
>          V := span{f₀, …, f_{d−1}}.
> ```
> Then `τ₀, …, τ_{d−1} ∈ [T, 2T]`, `h_{f_k}(z) = φ̂(z − τ_k)`, and since `φ̂`
> is real on `ℝ` we have `conj(φ̂)(z̄) = φ̂(z)`. We define the `d × d` matrices
> ```
> (2.20)   G_{kl} := W(f_k, f_l) = Σ_ρ m_ρ φ̂(γ_ρ − τ_k) φ̂(γ_ρ − τ_l)
>                  = ∫_ℝ φ̂(τ − τ_k) φ̂(τ − τ_l) ν_X(τ) dτ,
>          G̃ := (1/L) G,
> ```
> the two expressions agreeing by Proposition 2.1.

> **Lemma 2.2 (Poisson summation for the Gabor system).** For all
> `τ, τ′ ∈ ℝ`,
> ```
> K_∞(τ, τ′) := Σ_{k ∈ ℤ} φ̂(τ − τ_k) φ̂(τ′ − τ_k) = L Φ(τ − τ′),
> ```
> in particular `Σ_{k ∈ ℤ} φ̂(τ − τ_k)² = a L².`

### 4.3 Arithmetic inputs and the pointwise bound (§5.1)

> **Lemma 5.1.** For `x ≥ 2`,
> ```
> (5.1)   Σ_{n ≤ x} Λ(n) ≪ x,   Σ_{n ≤ x} Λ(n)/√n ≤ 3√x  (x ≥ x₀),
>         Σ_{n ≤ x} Λ(n)/(√n log n) ≪ √x/log x,   Σ_{n ≤ x} Λ(n)² ≪ x log x,
>
> (5.2)   Σ_{n ≤ x} Λ(n)²/n = (log x)²/2 + O(log x),
>         Σ_{n ≤ x} (Λ(n)²/n)(log x − log n) = (log x)³/6 + O((log x)²).
> ```

> We shall use the following pointwise bound for `ν_X`. By (2.8), (2.9) and
> (5.1), for `T ≥ T₀`,
> ```
> (5.4)   |ν_X(τ)| ≤ B + log⁺(|τ|/4T)   (τ ∈ ℝ),
>         |ν_X(τ)| ≤ B   (|τ| ≤ 4T),
>         B := l + 4√X,   B² ≪ l² + X.
> ```

### 4.4 Reduction of `tr G̃²` to a double integral (§5.3)

> **5.3. Reduction of `tr G̃²` to a double integral over `I × I`.** Put
> ```
> (5.5)   K(τ, τ′) := Σ_{0 ≤ k < d} φ̂(τ − τ_k) φ̂(τ′ − τ_k),
>         K_out := K_∞ − K = Σ_{k ∈ ℤ \ [0,d)} φ̂(τ − τ_k) φ̂(τ′ − τ_k),
> ```
> so that `K_∞ = L Φ(τ − τ′)` by Lemma 2.2. From (2.20),
> ```
> (5.6)   L² tr G̃² = Σ_{k,l < d} G²_{kl} = ∬_{ℝ²} K(τ, τ′)² ν_X(τ) ν_X(τ′) dτ dτ′,
> ```
> the interchange being justified by absolute convergence
> (`|K(τ, τ′)| ≤ Σ_k ψ(τ − τ_k) ψ(τ′ − τ_k)`, `ψ(r) ≪ r^{−2}`, and (5.4)).
> By Cauchy–Schwarz and Lemma 2.2,
> ```
> (5.7)   |K(τ, τ′)| ≤ (Σ_{k ∈ ℤ} φ̂(τ − τ_k)²)^{1/2} (Σ_{k ∈ ℤ} φ̂(τ′ − τ_k)²)^{1/2} = aL²,
>         |K_∞(τ, τ′)| ≤ L ∫ φ² = aL²,
>         |K_out(τ, τ′)| ≤ Σ_{k ∉ [0,d)} ψ(τ − τ_k) ψ(τ′ − τ_k).
> ```

### 4.5 **Lemma 5.4 and its proof — verbatim**

*(From [SOURCE], version 1, printed page 16 = PDF page 16, top of page through
the end of the proof; the surrounding matter §5.3 above is printed page 15,
and §5.4 "Evaluation of M" begins on the same page 16 immediately after.)*

> **Lemma 5.4 (End effects).** For `T ≥ T₀`,
> ```
> tr G̃² = M + O(L l log l (l² + X)),     M := ∬_{I×I} Φ(τ − τ′)² ν_X(τ) ν_X(τ′) dτ dτ′.
> ```
>
> *Proof.* Write the right-hand side of (5.6) as
> `∬_{I×I} K_∞² ν ν′ + E₁ + E₂` with `ν := ν_X(τ)`, `ν′ := ν_X(τ′)`,
> `E₁ := ∬_{I×I} (K² − K_∞²) ν ν′` and `E₂ := ∬_{(I×I)^c} K² ν ν′`; note
> `∬_{I×I} K_∞² ν ν′ = L² M`.
>
> *Bound for `E₁`.* By (5.7), `|K² − K_∞²| = |K_out| |K + K_∞| ≤ 2aL²|K_out|`,
> and `|ν|, |ν′| ≤ B` on `I` by (5.4). Hence
> ```
> |E₁| ≤ 2L²B² Σ_{k ∉ [0,d)} ( ∫_I ψ(τ − τ_k) dτ )² .
> ```
> For `k = −j` (`j ≥ 1`) we have `dist(τ_k, I) = jh`; for `k = d + 1 + j`
> (`j ≥ 0`) we have `τ_k ≥ 2T + jh` because `T + (d+1)h > 2T`. Since
> `∫_Δ^∞ ψ ≤ min(Ψ₀, c_ϱ/(wΔ)) ≤ min(Ψ₀, c_ϱ/Δ)` for `Δ > 0`, we get
> ```
> Σ_{k ∉ [0,d)} ( ∫_I ψ(τ − τ_k) dτ )²  ≤  2(2Ψ₀)² + 2 Σ_{j ≥ 1} min(Ψ₀, c_ϱ/(jh))²
>                                       ≤  10 Ψ₀² + 6 c_ϱ Ψ₀ / h  ≪  L log L,
> ```
> where the term `2(2Ψ₀)²` accounts for `k = d, d+1` (for which we only use
> `∫_ℝ ψ = 2Ψ₀`), the points `τ_{d+1+j}`, `j ≥ 1`, being at distance `≥ jh`
> to the right of `I`; the `j`-sum was split at `j = c_ϱ/(hΨ₀)`, and (2.18)
> was used. Thus `|E₁| ≪ L³ B² log L`.
>
> *Bound for `E₂`.* By symmetry `|E₂| ≤ 2 ∫_{τ ∉ I} ∫_{τ′ ∈ ℝ} K² |ν ν′|`.
> Using `K² ≤ aL²|K| ≤ L² Σ_{k < d} ψ(τ − τ_k) ψ(τ′ − τ_k)`,
> ```
> |E₂| ≤ 2L² Σ_{k < d} ( ∫_{τ ∉ I} ψ(τ − τ_k) |ν_X(τ)| dτ )
>                      ( ∫_ℝ ψ(τ′ − τ_k) |ν_X(τ′)| dτ′ ) .
> ```
> In the second factor, the range `|τ′ − τ_k| ≤ 2T` has `|τ′| ≤ 4T` and
> contributes at most `2Ψ₀B`; on `|τ′ − τ_k| =: r > 2T` we have `|τ′| ≤ 2r`,
> `|ν_X(τ′)| ≤ B + log(r/T)` and `ψ(r) ≤ c_ϱ r^{−2}`, contributing `≪ B/T`.
> So the second factor is `≤ 3Ψ₀B` uniformly in `k`. The sum over `k` of the
> first factor equals `∫_{τ ∉ I} |ν_X(τ)| σ(τ) dτ` with
> `σ(τ) := Σ_{k < d} ψ(τ − τ_k)`. For `τ ∉ I` let `Δ := dist(τ, I)`; the
> numbers `|τ − τ_k|`, `0 ≤ k < d`, are `≥ Δ`, `≥ Δ + h`, `≥ Δ + 2h`, … in
> increasing order, and `ψ` is decreasing, so
> ```
> σ(τ) ≤ Σ_{j ≥ 0} ψ(Δ + jh) ≤ ψ(Δ) + (1/h) ∫_Δ^∞ ψ ≤ ψ(Δ) + (L/2π) min(Ψ₀, c_ϱ/Δ),
> σ(τ) ≤ d ψ(Δ) ≤ d c_ϱ / Δ² .
> ```
> On `Δ ≤ 2T` (where `|τ| ≤ 4T`, `|ν_X| ≤ B`) this gives
> `∫ |ν_X| σ ≤ 2B[Ψ₀ + (L/2π)(c_ϱ + c_ϱ log(2TΨ₀/c_ϱ))] ≤ 2B(Ψ₀ + c_ϱ L log T)`;
> on `Δ > 2T` (where `|τ| ≤ 2Δ`, `|ν_X(τ)| ≤ B + log(Δ/T)`) it gives
> `≤ 2 ∫_{2T}^∞ d c_ϱ (B + log(Δ/T)) Δ^{−2} dΔ ≪ c_ϱ L B`. Hence
> `∫_{τ ∉ I} |ν_X| σ ≪ B L l` and `|E₂| ≪ L² · Ψ₀ B · B L l ≪ L³ B² l log L`.
>
> Together, `L² tr G̃² = L² M + O(L³ B² l log L)`; divide by `L²` and use
> `B² ≪ l² + X`, `log L ≤ log l` (as `λ ≤ 1`). □

### 4.6 What immediately follows Lemma 5.4 in [SOURCE] (§5.4)

Included because it fixes the shape of the main term `M`.

> **5.4. Evaluation of `M`.** For functions `u₁, u₂` on `I` write
> ```
> M[u₁, u₂] := ∬_{I×I} Φ(τ − τ′)² u₁(τ) u₂(τ′) dτ dτ′,
> ```
> a symmetric bilinear form (`Φ²` is even), so that
> ```
> (5.8)   M = M[μ, μ] + M[P_X, P_X] + 2M[μ, P_X] + 2M[μ, Π_X]
>             + 2M[P_X, Π_X] + M[Π_X, Π_X].
> ```
>
> Recall `∫_ℝ Φ² = 2π b L`, `∫_ℝ Φ(x)² |x| dx ≪ log L` (by (2.17), (2.18))
> and, by Fourier inversion of `Φ² = ĝ` (`g` even, continuous, compactly
> supported),
> ```
> (5.9)   ∫_ℝ Φ(x)² e^{ixy} dx = 2π g(y)   (y ∈ ℝ).
> ```
>
> **Proposition 5.5.**
> `M[μ, μ] = 2π b L ∫_T^{2T} μ² + O(l² log L) = (b L T ℓ₁²/2π)(1 + O(l^{−2})) + O(l² log L)`.

---

## 5. VERBATIM MATERIAL FROM [ARTICLE]

### 5.1 The reduction step (R2) — the claim in the body

> **(R2) End effects must be averaged first.** The paper's `E₁, E₂` bounds
> (its Lemma 5.4) use the pointwise bound `|ν_χ| ≤ B ≈ l + 4√X`; per
> character, `√X = (qT)^{λ/2}` is a fatal power of `q`. But both errors are
> bilinear in `(ν, ν′)`, so we run them on the *averaged* kernel
> `avg_χ[ν_χ(τ) ν_χ(τ′)]`. By Cauchy–Schwarz over the family this is
> `≤ B̄(τ) B̄(τ′)` with `B̄(τ)² := avg_χ ν_χ(τ)² ≪ (l + log(2 + |τ|/T))²` —
> bounded `≪ l²` on compact windows, with the archimedean growth at large
> `|τ|` absorbed by the stretched-exponential Gevrey envelope exactly as in
> the paper's own `E₂` treatment (a flat "`≪ l²` pointwise" claim would be
> false on the unbounded region): the effective `B²` is `l²`, not `X`, and
> Lemma 5.4's error becomes `O(L³ l² · log`-factors`)` — the error/main ratio
> is `≍ L l / T`, so relative `o(1)` for `T ≫ (log q)^{2+ε}`, which the setup
> satisfies.
> The majorant `B̄(τ)² ≪ l²` is proved *freestanding* in Appendix B — from
> character orthogonality, an elementary Chebyshev–Mertens diagonal bound and
> the size relation `X < q/2` alone, with no input from Lemma (off-diagonal),
> and fully uniform in `τ`, with its exact identity machine-checked in
> Lean 4. That appendix also writes out, in B.6, the exact import
> specification this step consumes from the paper's Lemma 5.4, and states
> what the substitution of `B̄(τ)B̄(τ′)` for its constant `B²` still leaves
> open.

### 5.2 [ARTICLE] Appendix B.1 (the object)

> For `τ ∈ ℝ` and real `X ≥ 2` put
> ```
> a_n(τ) := Λ(n) n^{−1/2 − iτ},   S_χ(τ) := Σ_{n ≤ X} Λ(n) χ(n) n^{−1/2−iτ}
>                                          = Σ_{n ≤ X} a_n(τ) χ(n),
> ```
> so that `P_{X,χ}(τ) = −(1/π) Re S_χ(τ)` and `ν_{X,χ} = μ_{κ(χ)} + P_{X,χ}`
> as in Lemma (averaged trace) (no pole term: `χ ≠ χ₀`). Write
> `avg_χ := (q−2)^{−1} Σ_{χ ≠ χ₀}` and `avg_χ^even`, `avg_χ^odd` for the
> averages over the non-principal characters of each parity.

### 5.3 [ARTICLE] Appendix B.2 — the decoupling lemma (Lemma F), verbatim

> **Lemma F (freestanding family second moment).** Let `q ≥ 5` be prime and
> let `2 ≤ X < q/2`. Then, for *every* `τ ∈ ℝ`:
>
> *(i) Exact identity (full family).*
> ```
> avg_χ |S_χ(τ)|² = ((q−1)/(q−2)) Σ_{n ≤ X} Λ(n)²/n
>                   − (1/(q−2)) | Σ_{n ≤ X} Λ(n) n^{−1/2−iτ} |² .
> ```
>
> *(ii) Exact identities (parity blocks).*
> ```
> avg^odd_χ |S_χ(τ)|²  = Σ_{n ≤ X} Λ(n)²/n     (exactly),
> avg^even_χ |S_χ(τ)|² = ((q−1)/(q−3)) Σ_{n ≤ X} Λ(n)²/n
>                        − (2/(q−3)) | Σ_{n ≤ X} Λ(n) n^{−1/2−iτ} |² .
> ```
>
> *(iii) Bound.* The subtracted terms in (i) and (ii) are `≤ 0`, hence with
> `L = log X`
> ```
> avg_χ |S_χ(τ)|²  ≤  (1 + 1/(q−2)) Σ_{n ≤ X} Λ(n)²/n  ≤  (1 + 1/(q−2)) L(L+2),
> ```
> and the same with `1/(q−2)` replaced by `2/(q−3)` for each parity block;
> sharply `Σ_{n ≤ X} Λ(n)²/n = L²/2 + O(L)`. In particular
> `avg_χ |S_χ(τ)|² ≪ L² ≤ l²` *uniformly in `τ ∈ ℝ`* — the bound does not
> depend on `τ` at all.
>
> *(iv) Consequence for the (R2) majorant.* With
> `M(τ) := max_{κ ∈ {0,1}} |μ_κ(τ)|`,
> ```
> B̄(τ) := (avg_χ ν_χ(τ)²)^{1/2}  ≤  M(τ) + (1/π)(avg_χ |S_χ(τ)|²)^{1/2}
>                                 ≤  M(τ) + (1/π)(1 + 1/(q−2))^{1/2} √(L(L+2)),
> ```
> and, for all `τ ∈ ℝ` and `q ≥ 3`,
> ```
> M(τ)  ≤  (1/2π)( log( q(2 + |τ|)/2π ) + 5 ),
> B̄(τ) ≤  (1/2π)( l + log(2 + |τ|/T) ) + L/π + O(1)  ≪  l + log(2 + |τ|/T),
> ```
> which is exactly the majorant asserted in (R2), with an explicit constant:
> on `|τ| ≤ 2T` one gets `B̄(τ) ≤ (3/2π + o(1)) l ≤ 0.478 l`, i.e.
> `B̄(τ)² ≤ 0.229 l²`; with the sharp `L²/2` in place of `L(L+2)`,
> `B̄(τ) ≤ 0.385 l` and `B̄(τ)² ≤ 0.148 l²`.

> Everything is proved from: full orthogonality of the character group mod a
> prime; the elementary bound `Σ_{n ≤ x} Λ(n)/n ≤ log x + 2`; `|Re z| ≤ |z|`;
> Minkowski's inequality in the finite measure space of the family; and
> Stirling for `Γ′/Γ`.

Verbatim from [ARTICLE] B.3, Step 6, on the archimedean part (the source of
the `τ`-growth in `B̄`):

> `μ_κ` depends on `χ` only through `κ(χ)`, hence is deterministic on each
> parity block and takes at most two values overall:
> `avg_χ μ_{κ(χ)}(τ)² ≤ M(τ)²`. From the repository draft's Appendix B.3
> (Binet/Stirling remainder with explicit constants, uniformly in `q` and
> `κ`), `|μ_κ(τ) − (1/2π) log(q|τ|/2π)| ≤ τ^{−2}` for `|τ| ≥ 1`; and for
> `|τ| ≤ 1`, `Re ψ(¼ + κ/2 + iτ/2) ≥ ψ(¼) = −γ − 3 log 2 − π/2 > −4.23` with
> `Re ψ` increasing in `|τ|`. Both regimes are contained in the displayed
> bound for `M(τ)`; on the window scale, writing `|τ| = uT`,
> `log(q|τ|/2π) = l + log u`, so `M(τ) ≤ (1/2π)(l + log(2 + |τ|/T)) + O(1)`
> and `M(τ)² = (l²/4π²)(1 + O(1/l))` on `I`. For the cross terms use
> Minkowski's inequality in `L²` of the family — the finite probability space
> `{χ ≠ χ₀}` with the uniform measure —
> ```
> B̄(τ) = ‖ν_·(τ)‖_{L²(avg)} ≤ ‖μ_{κ(·)}(τ)‖_{L²(avg)} + ‖P_{X,·}(τ)‖_{L²(avg)}
>       ≤ M(τ) + (1/π)(avg_χ |S_χ(τ)|²)^{1/2},
> ```
> equivalently Cauchy–Schwarz over the family between the two pure parts.
> With `L = λl ≤ l`, `1/2π = 0.15916` and `1/π = 0.31831` this proves (iv).

Verbatim from [ARTICLE] B.4 (the hypothesis `X < q/2`):

> For fixed `λ < 1`, `X/(q/2) = 2 q^{−(1−λ)} ((log q)^{2+ε₀}/2π)^λ → 0`,
> since `q^{−(1−λ)}` beats every power of `log q`; so `X < q/2` for
> `q ≥ q₀(λ, ε₀)`. At the endgame `λ(q) = 1 − 1/log log q` the margin is not
> a power of `q` and must be checked: `X < q/2 ⟺ λl < log q − log 2 ⟺
> l/log log q > (2+ε₀) log log q − log π`, for which
> `log q > (2+ε₀)(log log q)²` is sufficient (using `l > log q`) […] and it
> holds for all `q ≥ q₀(ε₀)`. The dependence on `ε₀` is real, not cosmetic:
> numerically the criterion holds for all `log q ≥ 3` at `ε₀ ∈ {0.1, 1.0}`
> but *fails* for `log q ∈ [8, 32]` at `ε₀ = 2`.

### 5.4 [ARTICLE] Appendix B.5 — `τ`-uniformity and the declared open item, verbatim

> **B.5 (`τ`-uniformity, verification, and the honest limitation).** (R2)
> needs the majorant on all of `ℝ²`: `E₁` is a lattice-tail integral and `E₂`
> an `I′`-truncation error, both over unbounded regions — which is why the
> article inserts the parenthesis that a flat "`≪ l²` pointwise" claim would
> be false there. Lemma F is *completely `τ`-uniform for the prime part* (the
> bound in (iii) contains no `τ` whatsoever, because the diagonal collapse
> removes every oscillating factor), so the entire `τ`-dependence of `B̄` is
> localised in the explicit archimedean function `M(τ)` with the growth
> `log(2 + |τ|/T)`. This is strictly stronger, and more transparent, than the
> shape `≪ (l + log(2 + |τ|/T))²` asserted in (R2), which conflated the two
> parts.
>
> *Scope and limitation* (carried over unchanged). What Lemma F bounds is the
> *diagonal* `avg_χ ν_χ(τ)²`, not `avg_χ ν_χ(τ) ν_χ(τ′)`; that is legitimate
> *only because* (R2) applies Cauchy–Schwarz over the family first, and a
> revision wanting the sharp off-diagonal kernel (as (R1) does) is not served
> by it — there the `mn ≡ ±1` classes return. Two further honesty points.
> First, Lemma F removes (R2) from the cycle; it does *not* by itself prove
> that the pair Lemma (off-diagonal) ↔ (R5) is well-founded — that pair is
> now a leaf consumed only by the assembly, and whether *that* pairing is
> itself circular is a separate question. Second, and this is the single
> genuinely open item in (R2): whether the source paper's Lemma 5.4 survives
> the replacement of its *constant* pointwise bound `B²` by the *function*
> `B̄(τ) B̄(τ′)` — i.e. whether the envelope integrals
> `∫ ψ(r)(l + log(2 + |r|/T)) dr` and their two-dimensional analogues
> converge with the claimed size — is not established by Lemma F, which
> supplies only the majorant's shape. That import is specified exactly in
> B.6, and is the spot the repository's C.1′ marks "fix after review". Until
> the matching is checked, this appendix is a proposed decoupling of (R2),
> not a validation of it.

### 5.5 [ARTICLE] Appendix B.6 — the import specification, verbatim (THE CLAIM TO BE CHECKED)

> **B.6 (the Lemma 5.4 import specification; repository draft, Appendix C.1′).**
> With `K_d(τ, τ′) := Σ_{0 ≤ k < d} φ̂(τ − τ_k) φ̂(τ′ − τ_k)` and `K_∞` its
> bi-infinite extension, the two end effects of passing from the lattice sum
> to the double integral are
> ```
> E₁ := ∬_{ℝ²} (K_d² − K_∞²) ν(τ) ν(τ′) dτ dτ′,    E₂ := the I′-truncation error,
> ```
> `E₁` bounded through the source paper's (5.7),
> `|K_d² − K_∞²| ≤ 2aL² |K_out|` with `K_out` the outside-lattice part.
> (Kernel corrected: an earlier draft wrote `(K_∞ − K_d)²` here, which is
> wrong algebra; bilinearity and the final estimate are unchanged.)
>
> *What Lemma 5.4 needs* is exactly two inputs: **(a)** an envelope
> `|φ̂(r)| ≤ ψ(r)` with `ψ` integrable and decaying — take the piecewise
> envelope `ψ(r) := ‖φ‖₁` for `|r| ≤ 1` (the transform of a compactly
> supported window is bounded near zero) and
> `ψ(r) ≪ (1 + wr)|r|^{−1} e^{−(2/3)√(w|r|)}` for `|r| > 1` (Appendix A); the
> `|r| ≤ 1` branch repairs the `|r|^{−1}`-singularity of the Gevrey form at
> the origin, so `ψ` is literally globally integrable, and the decay branch
> is stronger than the `r^{−2}` the proof needs — and **(b)** a *pointwise*
> bound `|ν(τ) ν(τ′)| ≤ B²` on the relevant region.
>
> *The `B̄`-substitution.* Both `E₁` and `E₂` are bilinear in `(ν, ν′)`; the
> family average is a finite sum over `q − 2` characters and, for each `χ`,
> the double integral converges absolutely
> (`|K| ≤ Σ_k ψ(τ − τ_k) ψ(τ′ − τ_k)` with `ψ` integrable,
> `|ν_{X,χ}| ≤ l + 4√X` pointwise), so the average commutes with the
> integrals and with the `E₁/E₂` splitting and both may be run on the
> averaged kernel `W(τ, τ′) := avg_χ[ν_χ(τ) ν_χ(τ′)]`. Per character
> `B ≈ l + 4√X` is fatal (`√X = (qT)^{λ/2}` is a power of `q`); the
> substitution replaces (b) by `|W(τ, τ′)| ≤ B̄(τ) B̄(τ′)` with `B̄` the
> function of Lemma F. Because `μ_κ` grows logarithmically in `|τ|`, the
> substituted bound is *not* uniform on all of `ℝ²`; the growth is absorbed
> by the stretched-exponential envelope exactly as in Lemma (Gevrey strip
> bound) — this is the step marked "fix after review" and it remains (R2)'s
> own content, not Lemma F's.
>
> *The resulting accounting.* With `B̄²` in place of `B²` the lattice-tail
> piece is `≪ B̄² L · (envelope mass beyond the lattice) ≪ l² L (qT)^{−K′}`
> (the Gevrey tail at distance `≥` the window length) and the boundary piece
> is `≪ B̄² L³ · (envelope mass beyond D₀)`; collected,
> `E₁ + E₂ ≪ L³ l² · (log-factors)` against the main term `≍ L² T l`, a ratio
> `≍ L l / T ≍ l²/T = (log q)^{−ε₀} = o(1)`. No step uses a per-character
> pointwise bound; this is the display consumed in (R2).
>
> *Retired justification.* The repository's C.1/C.1′ justified the pointwise
> input by "the diagonal `Σ Λ²/n ≪ l²` plus congruence classes `o(1)` — where
> the `mn ≡ ±1` classes use the REPAIRED case-(iv) counting"; that route is
> superseded by Lemma F. Under `X < q/2` there are no congruence terms to
> count, and no `mn ≡ ±1` class enters the diagonal at all.

### 5.6 [ARTICLE] — the Gevrey envelope, verbatim

The envelope referred to as "(a)" in B.6 and as "the stretched-exponential
Gevrey envelope" in (R2).

> **Lemma (Gevrey strip bound).** For all `r ≠ 0` and `|y| ≤ 1/2` (with `w`
> the ramp width of the Setup, `w = 1` in our normalization),
> ```
> |φ̂(r − iy)|  ≤  e^{L|y|/2} · C_ϱ · (1 + w|r|) · |r|^{−1} · e^{−(2/3)√(w|r|)},
> C_ϱ = 2 e^{9/2}/I_b ≤ 2.6·10⁴ .
> ```

> **A.3 (transform decay).** `k`-fold integration by parts on a ramp of width
> `w`: `|φ̂(r)| ≤ 2w ‖ϱ_B^{(k)}‖ (w|r|)^{−k}|r|^{−1}`-shape; with A.2 and
> Stirling, optimizing `k ≈ (1/3)√(w|r|)` gives
> `|φ̂(r)| ≤ C_ϱ (1 + w|r|)|r|^{−1} e^{−(2/3)√(w|r|)}`,
> `C_ϱ = 2 e^{9/2}/I_b`. Measured: `e^{2.85 − 1.444√β}` (`R² = 0.995`) — the
> rigorous `2/3` is conservative by a factor `≈ 2.2` in the exponent.

> **A.4 (strip).** On `|Im z| ≤ 1/2` the support `|u| ≤ L/2` gives the factor
> `e^{L|y|/2} ≤ X^{1/4}` per transform, `X^{1/2}` after squaring.

> **A.2 (product ramp).** `ϱ_B′(x) = I_b^{−1} h(x) h(1−x)` with
> `I_b = 7.0299·10^{−3}`: Leibniz with the EXACT evaluation
> `Σ_j C(k,j)(j!)² 9^j ((k−j)!)² 9^{k−j} = 9^k k! Σ_j j!(k−j)! ≤ (k+1)(k!)² 9^k`
> (each `j!(k−j)! ≤ k!`) — Gevrey-2 with base `9` […]

Note for orientation: `‖φ‖₁ ≤ L` (since `0 ≤ φ ≤ 1` with
`supp φ = [−L/2, L/2]`), which is consistent with the `|r| ≤ 1` branch of the
B.6 envelope and with (2.17)'s `min(L, …)`.

---

## 6. SUMMARY OF WHAT MUST BE ESTABLISHED

Restating, so there is no ambiguity about the target. In the family setting
of §3.3 (so: `ℓ = log(qT/2π)`, `T = (log q)^{2+ε₀}`, `λ = λ(q) = 1 − 1/log log q`,
`L = λℓ`, `X = e^L`, `I = (T, 2T]`, `I′ = (T − D₀, 2T + D₀]`, `D₀ ≍ ℓ²`,
lattice `τ_k = T + 2πk/L`, `0 ≤ k < d = ⌊LT/2π⌋`, `h = 2π/L`, envelope `ψ` as
in B.6(a) / (2.17), kernels `K = K_d`, `K_∞`, `K_out` as in (5.5)), and with

```
W(τ, τ′) := avg_χ[ν_χ(τ) ν_χ(τ′)],     |W(τ, τ′)| ≤ B̄(τ) B̄(τ′),
B̄(τ)² ≪ (ℓ + log(2 + |τ|/T))²   (Lemma F(iv)),
```

run Lemma 5.4's proof with `|ν(τ)ν(τ′)| ≤ B²` replaced throughout by
`|W(τ, τ′)| ≤ B̄(τ)B̄(τ′)` and establish, or refute:

* **(T1)** `|E₁| + |E₂| ≪ L³ ℓ² · (explicitly enumerated logarithmic factors)`,
  with every such factor named and bounded (requirement 1.1.2);
* **(T2)** the main term is `≍ L² T ℓ`;
* **(T3)** the ratio (T1)/(T2) is `o(1)` as `q → ∞` **for every fixed
  `ε₀ > 0`**, with no surviving positive power of `log q`.

Also address, as part of the line-by-line pass:

* the justification of the commutation of `avg_χ` with the double integrals
  and with the `E₁/E₂` splitting (B.6 asserts it; verify it);
* the two places where Lemma 5.4's proof uses `|ν_X| ≤ B` on a bounded range
  and `|ν_X(τ)| ≤ B + log⁺(|τ|/4T)` on the unbounded range, and what these
  become under `B̄`;
* whether the region of integration for `E₁` is `I × I` (as in [SOURCE]'s
  proof) or `ℝ²` (as in B.6's display), and what difference, if any, that
  makes to the bound;
* whether `I′` (with margins `D₀ ≍ ℓ²`) rather than `I` as the truncation
  window changes any step;
* the interaction between the `√X`-carrying strip factor of A.4 and any step
  that uses it, if any such step arises.

---

## 7. REQUIRED OUTPUT STRUCTURE

Write to the single file the runner names, and to no other file. Suggested
headings (adapt as needed, but all of these contents must be present):

1. **Setup and conventions.** The objects you will work with, and any
   symbolic constants you carry.
2. **Line-by-line pass through Lemma 5.4.** Each displayed inequality of the
   proof in §4.5, in order, with its status under the substitution.
3. **The bound for `E₁`,** with every logarithmic factor named and the final
   explicit-exponent inequality.
4. **The bound for `E₂`,** likewise.
5. **Interchange and convergence justifications,** collected.
6. **The main term and the ratio,** with (T2) and (T3) verified for every
   `ε₀ > 0`, exponents written out.
7. **VERDICT.** `VERDICT: CLOSES` with the final display, or
   `VERDICT: FAILS` with the obstruction precisely located.
8. **Confidence.** Self-assessed, with one sentence on what would move it.
9. **Three weakest steps.** Numbered, each with one sentence on why.
