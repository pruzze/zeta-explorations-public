# PHIPP-AUDIT — every consumer of a quantitative smoothness hypothesis on the window

**Question.** The article's window `φ` (Gevrey-2 flat-top) is a candidate for
replacement by a "K-box" whose second-derivative `L¹` norm is **not** `O(1)`:
`‖φ''‖₁ ≈ 2.8·√K` with `K ≈ 60–200`, i.e. `√L`-growth with `L = λl ≍ log q`.
The source paper's §7.1 lists `‖φ''‖₁, ‖(φ²)''‖₁ ≪ 1` among the minimal
hypotheses for its §§4–5. Does anything actually need those to be `O(1)`?

**Scope.** Consumers of `‖φ''‖₁`, `‖(φ²)''‖₁`, and any other *quantitative*
smoothness hypothesis, beyond: continuity, evenness, `0 ≤ φ ≤ 1`, compact
support, monotone ramps, plateau normalization.

**Sources read directly** (not via summary):
- `latex/family-theorem.tex` (4527 lines) — full read of §§1.2, 2 (Table 1
  A1–A8), Lemma `lem:gevrey`, Lemma `lem:tail` + `cor:tail`, Lemma `lem:trace`
  Step 1–2, §`sec:gaps` (G1)–(G3), Appendix B.5/B.6, Appendix D.1/D.6/D.7
  (Table 5).
- `claude-2026-more-than-two-thirds.pdf` — §§2.1–2.2 incl. (2.1), (2.11)–(2.18),
  Lemma 2.2, §4 (Prop 4.1, **Prop 4.2**, Remark 4.3, Prop 4.4, Prop 4.5),
  §5 (Lemma 5.1–5.2, Prop 5.3, §5.3, **Lemma 5.4**, Prop 5.5–5.7, Thm 5.8),
  §7.1, §7.2 Remark 7.1(iii), §7.3 + **Remark 7.2(iii)**, Appendix A, B.
- `external-review/alpoge-furman-2608.13637.pdf` — (2.7)–(2.8), (5.3)–(5.4),
  Prop 4.1–4.3, Remark 4.4, Prop 5.2 (`E₁`,`E₂`), Prop 5.4–5.5, Thm 5.7,
  Remark 6.1, §7.2.
- `experiment-5.4/BRIEF.md` §§5.4–5.6 (the frozen B.5/B.6 import specification).

Date: 23 August 2026.

---

## 0. Executive finding (read this before the table)

**No consumer anywhere requires `‖φ''‖₁ = O(1)`.** Across three documents the
quantity enters in exactly four ways, and every one of them tolerates `√L`
growth with orders of magnitude to spare:

| how it enters | consumers | tolerance |
|---|---|---|
| **qualitatively** (finiteness only; the bound is an identity or an admissibility condition) | Weil explicit formula; Poisson–Gabor identity | unbounded |
| **logarithmically** (inside `Ψ₀ = 4 + 2log(c_ϱL/4w)`) | source (2.18); article `Ψ₀` | `c_ϱ = q^{o(1)}` |
| **linearly** against a margin with a negative power of `T` or `log q` | source/AF Lemma 5.4 `E₁`,`E₂`; article Appendix B.6 | `c_ϱ = o((log q)^{2+ε₀}/(log log q)²)` |
| **squared** against a margin with a negative power of `T` or `q` | source Prop 4.2 / AF Prop 4.3; article `lem:tail` + condition A7 | `C = e^{o(l)} = q^{o(1)}` |

**But the audit does not end there, and the answer to "can we adopt the K-box"
is not simply yes.** The single place where a second-derivative norm enters
*squared and bare* — the tail bound, source Prop 4.2 / AF Prop 4.3 — is
**already not used by this article**, and was already replaced, because at
polylogarithmic height that bound is fatal *for every window whose only
transform decay is `r⁻²`*, regardless of the size of `‖φ''‖₁`. See §3.1.

Consequently the correct framing is:

> The §7.1 hypothesis list is **not** the binding constraint on the K-box.
> `‖φ''‖₁ ≪ 1` can be dropped outright. What the K-box must supply instead is
> a hypothesis that is **not on §7.1's list at all**: a quantified transform
> envelope strong enough to beat the strip factor `X^{1/2} = q^{λ/2+o(1)}` at
> a margin `D₀` that is only polylogarithmic in `q`. That obligation is real,
> it is what Appendix A currently discharges for the Gevrey window, and it
> must be re-discharged from scratch for the K-box.

Three genuine preconditions are recorded as **UNCLEAR** in §6; none is about
the *size* of `‖φ''‖₁`.

---

## 1. The two envelope channels (framing; everything below sorts into these)

The article carries two structurally different transform envelopes, and the
symbol `c_ϱ`/`C_ϱ` is overloaded between them. Keeping them apart is essential
to the verdicts.

**Channel A — the Gevrey stretched-exponential envelope.**
`family-theorem.tex:1125–1133` (`lem:gevrey`):

```latex
|\widehat\varphi(r - iy)| \;\le\; \e^{L|y|/2}\, C_\varrho\,
(1 + w|r|)\, |r|^{-1}\, \e^{-\frac{2}{3}\sqrt{w|r|}},
\qquad C_\varrho = 2\e^{9/2}/I_b \le 2.6\cdot 10^4 .
```

Produced by `k`-fold integration by parts on the ramp with `k ≈ √(w|r|)/3`
(A.3, lines 3001–3008). **It does not use `‖φ''‖₁`; it uses the whole Gevrey-2
derivative tower `‖ϱ_B^{(k)}‖`.** Constants: `C_ϱ ≤ 2.6·10⁴`, exponent
`c_ϱ = 2/3`.

**Channel B — the classical two-integrations-by-parts `r⁻²` envelope.**
Source (2.17):

```
max(|φ̂(r)|, |Φ(r)|) ≤ ψ(r) := min( L, 2/|r|, c_ϱ/(w r²) ),     (r ∈ ℝ)
```

with, from source (2.13),

```
‖φ'‖₁ = 2,   ‖φ''‖₁ = 2‖ϱ''‖₁/w,   ‖(φ²)'‖₁ = 2,   ‖(φ²)''‖₁ ≤ c_ϱ/w,
c_ϱ := 4‖ϱ'‖_∞ + 4‖ϱ''‖₁  (≥ 4).
```

**This is the channel that carries `‖φ''‖₁` and `‖(φ²)''‖₁`.** Because (2.17)
bounds the *maximum* of `|φ̂|` and `|Φ|`, the single constant `c_ϱ/w` must
dominate both `‖φ''‖₁` and `‖(φ²)''‖₁`; since `c_ϱ/w ≥ 4‖ϱ''‖₁/w = 2‖φ''‖₁`,
the binding one is `‖(φ²)''‖₁`. (This settles a dispute — see §7, refuted
finding R1.)

AF uses exactly the same two-channel-B constant, naming it `C_χ`:

```
232:   Here and below, Cχ := ∥(ϕ2)′′∥1 ≪χ 1.
457:(5.3)  max( |ϕ̂(r)|, |Φ(r)| ) ≤ ϑ(r) := min( L, 2/|r|, Cχ/(w r²) ),  (r ∈ ℝ)
```

**For the K-box audit:** the quantities named in the task (`‖φ''‖₁ ≈ 2.8√K`,
and its `(φ²)''` companion) are **Channel-B constants**. Channel A would be
replaced wholesale by whatever envelope the K-box provides.

---

## 2. Consumer inventory — the source paper (`claude-2026-more-than-two-thirds.pdf`)

### S1. Weil explicit formula, admissibility — §2.1 (2.1)–(2.2), Prop 2.1, Appendix A

Location: source §2.1, display (2.1); Prop 2.1's justification paragraph;
Appendix A ("Let `f, g ∈ C²_c(ℝ)` … `k ∈ C²_c(ℝ)` (`k'' = f'' ∗ g̃` is
continuous)").

```
(2.1)  |h_f(x + iy)| ≤ e^{|y|Λ_f} min( ‖f‖₁ , ‖f''‖₁ |x+iy|^{-2} ),  supp f ⊂ [−Λ_f, Λ_f],

Prop 2.1 justification:  |h_k(z)| ≤ e^{L|Im z|} ‖f''‖₁ ‖g''‖₁ |z|^{-4}
```

**Role.** Verifies the hypothesis of [IK04, Thm 5.12] — `h_k` holomorphic on
`|Im z| ≤ ½+ε` with `h_k(z) ≪ (1+|z|)^{-1-δ}` — and the absolute convergence of
`Σ_ρ m_ρ h_f(γ_ρ) h_g(γ_ρ)` via `Σ_ρ m_ρ|γ_ρ|^{-2} < ∞`.

**How it enters.** Purely qualitatively. The product `‖f''‖₁‖g''‖₁` appears in
a *convergence* criterion; no downstream bound retains it. A larger value
changes nothing whatsoever.

**Verdict: K-BOX-SAFE.** Tolerance unbounded in size. *Precondition:* `φ ∈ C²_c`
as a function class (see UNCLEAR U1).

---

### S2. Poisson summation for the Gabor system — Lemma 2.2

```
K_∞(τ, τ′) := Σ_{k∈ℤ} φ̂(τ − τ_k) φ̂(τ′ − τ_k) = L Φ(τ − τ′),
in particular Σ_{k∈ℤ} φ̂(τ − τ_k)² = a L².
```

Proof uses: `Υ(s) = O(|s|^{-4})` by (2.17), and "the Poisson summation formula
… holds for such `Υ` (both `Υ` and `Υ̂` are `O((1+|·|)^{-2})`)".

**Role.** The frame identity underlying `tr P ≤ N_on(I′)` (Prop 4.1(ii)) and
the normalization (4.4). Article: `lem:ranktrace`, and Table 5 row at
`family-theorem.tex:4265`.

**How it enters.** As a *hypothesis for the validity of Poisson summation*.
**The identity is exact — there is no aliasing error term** ("the Gabor system
at the critical density `h = 2π/L` has a translation-invariant frame kernel
with no aliasing error, for any window supported in an interval of length `L`").
`c_ϱ` therefore appears in no resulting bound at all.

**Verdict: K-BOX-SAFE.** Tolerance unbounded. This is the single most important
"looks like a consumer, isn't" item: there is **no Poisson-summation error term
anywhere** in either paper or in the article.

---

### S3. The envelope moments — (2.17)–(2.18)

```
(2.18)  Ψ₀ := ∫₀^∞ ψ(r) dr = 4 + 2 log( c_ϱ L / 4w ) ≪ log L,
        ∫_ℝ ψ(r)|r| dr = 8 + 8 log( c_ϱ L / 4w ) ≪ log L,
        ∫_ℝ ψ² ≤ 8L.
```

Independently reproduced in AF at line 464 with `Θ₀` in place of `Ψ₀`.

**Role.** The three envelope moments that Lemma 5.4 and Prop 5.5/5.7 consume.

**How it enters.** `c_ϱ` enters **inside a logarithm, exactly** (these are
equalities, not `≪`). `∫ψ²` does not depend on `c_ϱ` at all — it is governed by
the `L` and `2/|r|` branches. The crossover between the `2/|r|` and
`c_ϱ/(wr²)` branches sits at `|r| = c_ϱ/(2w)`; growing `c_ϱ` only pushes it
outward, adding `2 log(growth factor)` to `Ψ₀`.

**Margin, explicitly.** Current article values: `c_ϱ ≤ 31.3`, `w = 1`,
`L ≈ 323` at the `ε₀ = 1` threshold ⇒ `Ψ₀ = 4 + 2 log(2527) = 19.7`.
A K-box companion constant of, say, `c_ϱ ≈ 120` (`≈ 2.8√K` scaled up for the
`(φ²)` version at `K ≈ 200`) gives `Ψ₀ = 4 + 2 log(9690) = 22.4` — **a 14%
increase.**

**Verdict: K-BOX-SAFE.** Sharpest tolerated growth: anything with
`log c_ϱ = o(log L)` keeps `Ψ₀ ≍ log L` unchanged in order; anything with
`c_ϱ = q^{o(1)}` keeps `Ψ₀ = o(l)`. `√L` uses `½ log L` of an `o(log q)` budget.

---

### S4. The tail bound — **Proposition 4.2** (this is the one that matters)

```
                                        log(4T)                    2‖ϱ''‖₁
‖Ẽ‖ ≤ θ₀ := 4A₀ C₁² X^{1/2} ─────────── ,   C₁ := ‖φ''‖₁ = ───────── ,
                                          D₀²                        w

so that θ₀ ≤ 32 A₀ ‖ϱ''‖₁² l T^{λ/2−1} ≪ l T^{λ/2−1}.
Moreover ‖Ê‖₁ ≤ θ₀/(aL) ≤ 2θ₀/L.
```

AF's released analogue, Prop 4.3 (line 406–413): `‖Ẽ‖₁ ≪_χ T^{-1/2}`, proved
via `‖v_ρ‖₂² ≤ e^{L/2} C_χ² · h⁻¹ D⁻³`.

**Role.** Bounds the trace norm of the far-zero block `E` discarded from `G`.
Feeds (4.6) as `O(θ₀L⁻¹(1 + ‖Ĝ‖_F) + D₀ l)` and Prop 4.5's `n^θ_+`.

**How it enters.** `‖φ''‖₁` **squared**, as a bare multiplicative constant.
This is the only squared-and-bare occurrence in either paper. The proof chain:
`(2.1)` gives `|φ̂(r − iy)| ≤ e^{L/4}‖φ''‖₁ r⁻²  ≤ X^{1/4} C₁ r⁻²`; squaring
produces `C₁²` and the strip factor `X^{1/2}`; the `k`-sum over the lattice
gives `L D⁻³`; the shell sum gives `4A₀ log(4T) D₀⁻²`.

**Margin in the source's own regime** (`T → ∞`, `D₀ = T^{1/2}`, `λ ≤ 1`):
`θ₀ ≪ C₁² l T^{λ/2−1} ≤ C₁² l T^{-1/2}`. It is consumed as `θ₀ L⁻¹(1+‖Ĝ‖_F)`
against `N ≍ Tl`, so `C₁` may grow to `o(T^{1/4})` (AF sweep, corroborating:
`C_χ = o(T^{1/4})` from both Prop 4.2 and Prop 4.3). Also, Remark 4.3 gives the
slack in `D₀` directly: "any `D₀` with `T^{λ/4+ε} ≤ D₀ ≤ T^{1−ε}` would do".

**Verdict for the source's and AF's own theorems: K-BOX-SAFE.**
`‖φ''‖₁ ≍ √L ≍ √log T` against a tolerance `o(T^{1/4})` — the margin is a full
power of `T`. Structurally consistent: in both papers `C₁ ≍ 1/w` and `w = 1` is
an explicit *choice* (source (2.11) allows `1 ≤ w ≤ L/8` and says "the reader
loses nothing by taking `w = 1`"; AF line 440 `w := 1`), while the main-term
cost of the taper is only `6w/L` (source Prop 5.6). Setting `w ≍ L^{-1/2}`
gives exactly `C₁ ≍ √L` and a main-term loss `O(L^{-3/2})`.

**Verdict for THIS article: not a consumer — the bound is already unusable and
already replaced.** See §3.1. This is the decisive structural point of the
audit and is *not* a statement about `‖φ''‖₁`.

**Necessity of *some* second-derivative hypothesis.** Both papers state it
explicitly, and the statement is qualitative, not quantitative:

> source Remark 4.3: "Only `φ'' ∈ L¹` was used (`r⁻²` decay of `φ̂` off the
> real axis). For the sharp cut-off `φ = 1_{[−L/2,L/2]}` one has only
> `|φ̂(r − iy)| ≍ X^{|y|/2}/|r|` for generic `r`, and the right-hand side of
> (4.5) is then `≫ X^{1/2} l log(T/D₀)`, which is not `o(l)` for any
> `D₀ = T^{1−ε}`: some tapering is necessary."

> AF Remark 4.4: "The `C²` smoothing is necessary: … `|ϕ̂(r−iy)| ≍ X^{|y|/2}/|r|`
> … which is not `o(N)` for any `D₀ = T^{1−ε}`."

So the class hypothesis `φ'' ∈ L¹` is load-bearing; the *size* `‖φ''‖₁ ≪ 1`
is not.

---

### S5. End effects `E₁`, `E₂` — **Lemma 5.4**

```
tr G̃² = M + O( L l log l (l² + X) ),   M := ∬_{I×I} Φ(τ−τ′)² ν(τ)ν(τ′) dτ dτ′.

E₁ := ∬_{I×I}(K² − K_∞²) νν′ ,        E₂ := ∬_{(I×I)^c} K² νν′ .
```

**`E₁` — `c_ϱ` enters LINEARLY.** The source's own display:

```
Σ_{k∉[0,d)} ( ∫_I ψ(τ − τ_k) dτ )²  ≤  10 Ψ₀² + 6 c_ϱ Ψ₀ / h  ≪ L log L,
```

using `∫_Δ^∞ ψ ≤ min(Ψ₀, c_ϱ/(wΔ))` and the `j`-sum split at `j = c_ϱ/(hΨ₀)`.
With `h⁻¹ = L/2π` the second term is `(3/π) c_ϱ Ψ₀ L`, which dominates whenever
`Ψ₀ = o(L)` — so `|E₁| ≪ c_ϱ L³ B² Ψ₀`. AF line 541 is identical.

**`E₂` — `c_ϱ` enters LINEARLY.** The source's chain:

```
σ(τ) ≤ ψ(Δ) + (L/2π) min(Ψ₀, c_ϱ/Δ),      σ(τ) ≤ d ψ(Δ) ≤ d c_ϱ/Δ²,
∫|ν_X| σ ≤ 2B( Ψ₀ + (L/2π)( c_ϱ + c_ϱ log(2TΨ₀/c_ϱ) ) )  ≤ 2B( Ψ₀ + c_ϱ L log T ),
|E₂| ≪ L² · Ψ₀ B · B L l  ≪  L³ B² l log L.
```

Note `c_ϱ` appears once *inside* a logarithm with a **negative** sign
(`log(2TΨ₀/c_ϱ)`), which only helps as `c_ϱ` grows.

**Role.** The lattice-truncation and `I`-truncation errors in passing from
`tr G̃²` to the double integral `M`. This is the article's item (G1).

**Verdict: K-BOX-SAFE.** Tolerance quantified in §4.2 below (the article's
version is the operative one). In the source's own regime the binding
constraint is `E₂`: `c_ϱ = o(L/log L)`, i.e. `o(log T / log log T)` — the AF
sweep reached the same number independently, and it is corroborated by AF's
own Remark 6.1 rate `c_ψ log log T / log T`. `√L` sits a factor `√L/log L`
inside that.

---

### S6. The trace — Proposition 5.3

Uses `φ̂(r)² ≤ c_ϱ²/(w²r⁴)` in the `µ`-part (`|r| > τ_k/2 ≥ T/2`) and in the
`Π`-part, and `∫φ̂(r)²|r| dr ≪ log L` from (2.18).

**How it enters.** `c_ϱ` **squared**, but the resulting errors are
`G^µ_{kk} = 2πaLµ(τ_k) + O(log L/T)` and `|G^Π_{kk}| ≤ 6√X·2πaL/T + O(√X T⁻³)`,
i.e. divided by `T` or `T³`, against a main term `aL²N(T,2T) ≍ L²Tl`.

**Verdict: K-BOX-SAFE.** Tolerance is a full power of `T`. Moot for the
article: `lem:trace` there uses "exactly two facts about `S`: `0 ≤ S ≤ 1` and
`∫_ℝ S = 2πd/L = T+O(1)`" (`family-theorem.tex:4270–4274`) — window-free.

---

### S7. `M[µ,µ]`, `M[P_X,P_X]`, cross terms — Propositions 5.5–5.7

- **Prop 5.5** uses `∫_ℝ Φ(x)²|x| dx ≪ log L` — this is (2.18), i.e. `log c_ϱ`.
- **Prop 5.6** uses `|α_n^±| ≤ πbL` (no derivative) and, in the §7.1 general
  form, `|g'| ≤ ‖(φ²)'‖₁ ≤ 2` — **first** derivative only.
- **Prop 5.7** uses `∫_I |m'| ≤ 2l∫Φ² + T·O(T⁻¹)∫Φ² ≪ lL` — `µ'`, not `φ''`.

**Verdict: K-BOX-SAFE** (S5's tolerance covers `Prop 5.5`; the others carry no
second-derivative hypothesis at all).

---

### S8. §7.1 itself — the aggregate statement

```
7.1. … Nothing in Sections 4–5 used that ϕ is flat-topped, only: ϕ ∈ C²_c even,
0 ≤ ϕ ≤ 1, supp ϕ = [−L/2, L/2], ϕ nonincreasing in |u| (so ‖ϕ'‖₁ ≤ 2,
‖(ϕ²)'‖₁ ≤ 2), and ‖ϕ''‖₁, ‖(ϕ²)''‖₁ ≪ 1.
…
(7.2)  (tr G̃)²/tr G̃² = (λ₁a²/(b + λ₁²J)) N(T,2T) ( 1 + O( 1/L + (l²+X)log l/(Tl) + T^{λ/2−1} ) ),
with an implied constant depending on the window only through the norms listed.
```

**Reading.** The `≪ 1` in the hypothesis list is a *convenience for stating a
single uniform implied constant*, not a structural requirement: (7.2) says the
implied constant "depend[s] on the window only through the norms listed". If
those norms grow, the implied constant grows, and the only question is whether
the error still beats the main term — which is what S4/S5 answer, and they
answer it with polynomial-in-`T` margins.

Also worth recording: §7.1 replaces the last step of Prop 5.6 with partial
summation using `|g'| ≤ ‖(φ²)'‖₁ ≤ 2` — a **first**-derivative bound that is
`= 2` exactly for any unimodal window with `φ(0) = 1`, `φ(±L/2) = 0`.

**Verdict: K-BOX-SAFE.** No verdict-bearing content beyond S1–S7.

---

### S9. Remark 7.2(iii) — the source's own diagnosis of the conductor aspect

```
(iii) For families (e.g. all χ mod q, q → ∞) … one expects an averaged form of
Theorem E with proportion 2/3 for q → ∞ and T as small as a power of log q,
but this requires a different (Gevrey-class) taper in Proposition 4.2 and is
not carried out here.
```

**This is the source paper naming Prop 4.2 — and only Prop 4.2 — as the
obstruction to the polylog-height family setting.** It confirms the framing in
§0: the bottleneck is the *class* of the transform envelope, not the size of
`‖φ''‖₁`.

---

## 3. Consumer inventory — the article `latex/family-theorem.tex`

### 3.1 The pivotal fact: the article does not consume `‖φ''‖₁` in the tail

`family-theorem.tex:1175–1180` (proof of `lem:tail`):

```latex
The argument is \cite[Prop.~4.3]{AF26} (v1: \cite[Prop.~4.2]{paper}),
ported per character with the
Gevrey envelope of Lemma~\ref{lem:gevrey} in place of the source's
$\|\varphi''\|_1$ envelope $|\widehat\varphi(r-iy)| \le
X^{1/4}C_1r^{-2}$;
```

and `family-theorem.tex:1319–1326`:

```latex
One replacement, finally, is not an adaptation but
a substitution of inputs: the source's $r^{-4}$ envelope (its $\varphi''
\in L^1$) gives a shell sum $\asymp D_0^{-2}$ and permits $D_0 =
\sqrt T$; ours gives the stretched exponential, whose $D_0 \asymp l^2$
is what Corollary~\ref{cor:tail} needs and what
\cite[Remark~7.2(iii)]{paper} named as the obstruction to the
conductor aspect
```

**Why this is decisive, arithmetically.** The tail must beat the strip factor
`X^{1/2} = e^{L/2} = e^{λl/2}`, and `l = log(qT/2π) ≍ log q`, so
`X^{1/2} ≍ q^{λ/2}` — **a power of `q`**. The margin available is
`D₀ ≤ T = (log q)^{2+ε₀}` (condition A6), i.e. only *polylogarithmic* in `q`.
A `r⁻²` envelope yields a shell sum `≍ D₀⁻²`, so

```
θ₀ ≍ C₁² · q^{λ/2} · (log q)^{-2(2+ε₀)} · log(qT)  →  ∞
```

for **every** finite `C₁`. Setting `C₁ = 1` does not help; setting `C₁` to `√L`
does not hurt. `‖φ''‖₁` is simply not the operative variable here.

`C₁` appears **exactly once in the entire 4527-line article** — at line 1178,
naming the input being discarded. It is carried nowhere downstream.

**Verdict: NOT A CONSUMER.** The K-box faces no `‖φ''‖₁` obstruction at the
tail. It faces a *different* obligation, itemized as A1 below.

---

### A1. `lem:tail` + `cor:tail` + condition A7 — the K-box's real obligation

`family-theorem.tex:1165–1172`:

```latex
\lVert \widehat E_\chi\rVert_1 \;\ll\; C_\varrho^2\, X^{1/2}\, L\,
D_0\,\log(qT)\, \e^{-2c_\varrho\sqrt{wD_0}}, \qquad c_\varrho = 2/3 .
```

`family-theorem.tex:1336–1348` (`cor:tail`), the exponential balance:

```latex
X^{1/2}\e^{-2c_\varrho\sqrt{wD_0}} =
\exp\Bigl(\tfrac{\lambda l}{2} - \tfrac{\lambda l}{2}
\bigl(1+\tfrac{\varepsilon_0}{4}\bigr)\Bigr)
= \e^{-\lambda\varepsilon_0 l/8} = (qT/2\pi)^{-\lambda\varepsilon_0/8}
```

`family-theorem.tex:393–398` (Table 1, condition **A7**):

```latex
A7 & $C_\varrho^2\,L\,D_0\log(qT)\,\e^{-\lambda\varepsilon_0 l/8} \le 1$,
     with $C_\varrho = 2\e^{9/2}/I_b$
```

Table 2 (`433–435`) makes A7 the **binding** condition at `ε₀ ≥ 1`:
`q₀ = 10^{169.45}` at `ε₀ = 1`, `10^{77.14}` at `ε₀ = 2`, with
`C_ϱ² = 6.56·10⁸`.

**Role.** The Channel-A envelope constant, squared, and the decay *rate* `c_ϱ`,
which calibrates `D₀ = (3λ/8)²(1+ε₀/4)² l²` as `c_ϱ⁻²`.

**How a growing constant enters.** As a bare multiplier against
`e^{-λε₀l/8} = q^{-λε₀/8+o(1)}` — a genuine negative power of `q`. Any envelope
constant with `C = e^{o(l)} = q^{o(1)}` is absorbed asymptotically; the cost is
purely a shift in the effective threshold `q₀`.

**Quantified cost of `√L` growth in the envelope constant** (computed from A7's
exact form, solving for the largest root; script inline, values reproducible):

| `C²` factor | `ε₀ = 1`: `log₁₀ q₀` | `ε₀ = 2`: `log₁₀ q₀` |
|---|---|---|
| current, `C_ϱ² = 6.56·10⁸` | `169.43` | `77.12` |
| `× L` (i.e. `C → C·√L`) | `194.75` | `89.88` |
| `× 4.4` | `175.96` | `80.41` |

So a `√L`-growing envelope constant costs about **+25 orders of magnitude in
`q₀` at `ε₀ = 1`, +13 at `ε₀ = 2`**. In context this is small: the K-box is
very likely to *reduce* the constant outright, since `C_ϱ = 2e^{9/2}/I_b` is
inflated by `I_b = 7.0299·10⁻³` (the normalizing integral of the bump-product
ramp), a purely Gevrey artefact that a K-box does not carry.

**Verdict for the K-box: RE-DERIVATION REQUIRED, not fatal.** The obligation is:
supply an envelope `|φ̂(r − iy)| ≤ e^{L|y|/2} · E(|r|)` for the K-box such that

```
X^{1/2} · Σ_{k<d} E(|γ−τ_k|)²  summed over the shell  =  o(1)   at   D₀ ≲ T = (log q)^{2+ε₀}.
```

The task states the K-box achieves this at a **linear** margin `D₀ ≍ L` rather
than the Gevrey window's `D₀ ≍ l²` — which, if true, is a strict improvement
(it relaxes condition A6 `D₀ ≤ T`, and shrinks the `2N_χ(I′)/N̄ = 2(1+2D₀/T)`
buffer charge in condition A8 from `≍ l²/T = (log q)^{-ε₀}` to
`≍ l/T = (log q)^{-1-ε₀}`). **That is the actual reason to want the K-box, and
it has nothing to do with `‖φ''‖₁`.** It must be proved for the K-box, with an
explicit constant, and A7 restated in that constant. Steps 1, 3, 4 of the tail
proof are envelope-agnostic given monotonicity of the envelope (`1224–1245`,
`1261–1293`) and port unchanged.

---

### A2. `lem:trace`, Step 1 — the explicit formula (`C²_c`)

`family-theorem.tex:1407–1412`:

```latex
\emph{Step 1: the explicit formula per lattice state.} $\varphi$ is
$C^2$ --- in fact $C^\infty$, being Gevrey-2; $C^2_c$ is all the
explicit formula asks for, and is also the source's own \S7.1
minimal hypothesis (Lemma~\ref{lem:diag}, \emph{Import status}) ---
```

**Verdict: K-BOX-SAFE** in size; **UNCLEAR** on class — see U1.

---

### A3. `lem:trace`, Step 2 — the far range of the archimedean part

`family-theorem.tex:1442–1451`:

```latex
… the far range now controlled by the
Gevrey envelope of Lemma~\ref{lem:gevrey}, stronger than the $r^{-4}$
the source uses here --- each diagonal entry is
$\int\widehat\varphi(\tau-\tau_k)^2\mu_\kappa(\tau)\,d\tau =
2\pi aL\,\mu_\kappa(\tau_k) + O(\log L/T)$.
```

**Role.** The article's counterpart of S6. Notably the article *chose* the
Gevrey envelope here, but the source's `r⁻⁴` (i.e. `φ'' ∈ L¹`) also suffices —
the error is `O(log L/T)`, divided by `T`.

**How a growing constant enters.** Linearly (or quadratically, on the `r⁻⁴`
route) against `1/T`, feeding an error `O(L log L/T)` against a main term
`≍ L²Tl`. A `√L`-growing constant is absorbed with a full power of `T` to
spare.

**Verdict: K-BOX-SAFE.** Tolerance `= o(T·l) = o((log q)^{3+ε₀})`.

**Note (not a `φ`-consumer):** the *Riemann-sum* error in the same step,
`h Σ_{k<d} µ_κ(τ_k) = ∫_T^{2T} µ_κ + O(h µ_κ(2T))`, rests on **monotonicity of
`µ_κ`**, not on any smoothness of `φ`. There is **no Euler–Maclaurin step**
anywhere in the article (grep for "Euler" hits only "Euler–Lagrange" at line
4377, in D.8's numerics). This is the second important "looks like a consumer,
isn't".

---

### A4. Appendix B.6 / the (G1) end-effect accounting — the live Channel-B consumer

This is the **only place in the article where a second-derivative `L¹` norm is
carried with its size into a final bound.**

`family-theorem.tex:3468–3476`:

```latex
|\mathcal E_1| \;\le\; 2L^2\bar B_I^2 \sum_{k \notin [0,d)}
\Bigl(\int_I \psi(\tau - \tau_k)\,d\tau\Bigr)^2
\;\ll\; L^2\bar B_I^2\bigl(10\Psi_0^2 + \tfrac{3}{\pi}
c_\varrho\Psi_0 L\bigr) \;\ll\; c_\varrho\,L^3\,\bar B_I^2\,\Psi_0 ,
```

`family-theorem.tex:2649–2653` and `3487–3505` (collected):

```latex
|\mathcal E_1| + |\mathcal E_2| \;\ll\; c_\varrho L^3l^2\Psi_0
\bigl(\log T + \log\Psi_0 + O(1)\bigr) \;\asymp\;
(2+\varepsilon_0)L^3l^2(\log\log q)^2 ,
```

with `Ψ₀ = 4 + 2log(c_ϱL/4w) ≍ log L` (lines 2261, 4288), `B̄_I² ≤ 0.229 l²`
(Lemma F(iv)), `log T = (2+ε₀) log log q`, and the constant established as
`c_ϱ ≤ 31.3` from this article's own profile (line 2662).

Main term on the same `∬`-scale, and the ratio (`3506–3518`, `2280–2285`):

```latex
L^2\bar M \asymp (b/2\pi)L^3Tl^2,
\frac{\mathcal E_1 + \mathcal E_2}{L^2\bar M}
\;\asymp\; (2+\varepsilon_0)\,(\log\log q)^2\,(\log q)^{-(2+\varepsilon_0)} = o(1)
```

`3364–3368` (B.5) records that the two unbounded-range integrals converge "with
size `≪ c_ϱ l/T`, absorbed by the `c_ϱ/r²` envelope branch **alone**" — i.e.
this step genuinely and exclusively rests on the two-IBP hypothesis, with no
help from the Gevrey/K-box branch.

**Role.** The lattice-truncation (`E₁`) and `I`-truncation (`E₂`) errors of the
Lemma 5.4 import. This is item (G1), closed 17 Aug 2026 under the blind
protocol (two independent solvers + blind adjudication,
`experiment-5.4/{BRIEF.md,opus,fable,COMPARISON.md}`).

**How it enters.** `c_ϱ = ‖(φ²)''‖₁` **linearly** in the prefactor;
**logarithmically** inside `Ψ₀`; and with a *helpful* negative sign inside
`log(2TΨ₀/c_ϱ)`. Against a margin carrying `(log q)^{-(2+ε₀)}`.

**Margin, computed exactly.** The condition for `o(1)` is

```
c_ϱ · (log log q)² · (log q)^{-(2+ε₀)}  →  0     i.e.     c_ϱ = o( (log q)^{2+ε₀} / (log log q)² ).
```

At `ε₀ = 1` that is `c_ϱ = o((log q)³/(log log q)²)`. A K-box with
`‖(φ²)''‖₁ ≍ √K ≍ √L ≍ (log q)^{1/2}` leaves a margin of
**`(log q)^{2.5}/(log log q)²`** — two and a half spare powers of `log q`.

**Numerically at the `ε₀ = 1` threshold** (`log₁₀ q = 169.45`, `l = 406`,
`L = 338`): the current ratio is `3·(6.0)²/(406)³ ≈ 1.6·10⁻⁶`. Multiplying
`c_ϱ` from `31.3` to `≈ 120` and `Ψ₀` from `19.7` to `22.4` inflates the error
by a factor `≈ 4.4` — to `7·10⁻⁶`, against a budget of `o(1)`.

**Verdict: K-BOX-SAFE.** Sharpest tolerated growth:
`‖(φ²)''‖₁ = o((log q)^{2+ε₀}/(log log q)²) = o(T/(log log q)²)`.
`√L` growth is inside by two-and-a-half powers of `log q`.

*(Cross-check: the same computation in AF's own `T → ∞` regime gives the
binding constraint `C_χ = o(L/log L) = o(log T/log log T)`, which `√L` also
satisfies with a factor `√L/log L` to spare. Two independent regimes, same
conclusion.)*

---

### A5. Item (G3) — the one-integration-by-parts bound

`family-theorem.tex:2467–2472` and `4281–4282`:

```latex
one integration by parts gives $|\Phi(x)| \le
\|(\varphi^2)'\|_1/|x| = 2/|x|$ with no envelope input at all, so
$\mathcal D$'s error stays $O(L^2\log L)$ whatever happens to B.6.
```

**Role.** The second inner integral in the (5.10) reduction; feeds the diagonal
`D`'s error.

**How it enters.** `‖(φ²)'‖₁` **linearly**, and it is `= 2` *exactly* — the
total variation of a nonnegative unimodal function with `φ²(0) = 1`,
`φ²(±L/2) = 0`. This is a **first**-derivative quantity, explicitly excluded
from this audit's scope by the task's "monotone ramps" clause.

**Verdict: K-BOX-SAFE**, conditional on the K-box being nonincreasing in `|u|`
with peak value `1` (see U3).

---

### A6. `lem:diag` — the article's assertion of §7.1 admissibility

`family-theorem.tex:1662–1670`:

```latex
The Gevrey flat-top of Appendix~\ref{app:gevrey} at $w = 1$ satisfies
the source's own minimal hypothesis list for its \S\S4--5 (its
\S7.1: $\varphi \in C_c^2$ even, $0 \le \varphi \le 1$,
$\operatorname{supp}\varphi = [-\tfrac L2, \tfrac L2]$, $\varphi$
nonincreasing in $|u|$, $\|\varphi''\|_1, \|(\varphi^2)''\|_1 \ll
1$), and $w = 1$ is the source's own default …
```

This is the only place the two norms are jointly named for the *primary*
window. It is an assertion of admissibility, with no constant carried
downstream from here. Its numerical content is discharged at `4006–4018`
(inside Appendix D on the MT *variant*): `‖φ''‖₁ ≤ 10.43`,
`‖(φ²)''‖₁ ≤ 31.3` for the flat top (`+ O(1/L)` for the MT variant, giving
`13.1` and `32.6`).

**Verdict: K-BOX-SAFE** — dropping `‖φ''‖₁ ≪ 1` from this list requires only
that the sentence be reworded, since no downstream step consumes the `≪ 1`.
**Editorial obligation:** if the K-box is adopted, this sentence must not
continue to claim `≪ 1`; it should assert the *finiteness* of the two norms
and cite the K-box's own values.

---

### A7. Table 5 (Appendix D.6) — the article's own map of what does *not* see the profile

`family-theorem.tex:4255–4295`. This is an authoritative structural
cross-check, and it agrees with the inventory above:

| object | why the profile does not enter |
|---|---|
| `lem:blocks` | needs only that `φ` is real and even |
| `lem:ranktrace` | the full-grid Poisson identity `Σ_{k∈ℤ} φ̂(τ−τ_k)² = aL²`; `a` cancels |
| `lem:trace` | "exactly two facts about `S`: `0 ≤ S ≤ 1` and `∫_ℝ S = 2πd/L = T+O(1)`" |
| `lem:chars` | pure character orthogonality |
| `lem:offdiag` (i)–(iv), the `16π` | counting, Chebyshev, Cauchy–Schwarz; `b` cancels in the ratio |
| (R1), (R3)–(R6) | prime-side and orthogonality; (R3) sees the window only through `2πbL` |
| (G2), (G3) | `|∫_a^b e^{iθτ}dτ| ≤ min(b−a, 2/|θ|)`; `∫Φ² = 2πbL` Plancherel; `|Φ(x)| ≤ 2/|x|` |
| (G1)/B.6 | "sees the window only through the envelope `ψ` … `Ψ₀ = 4+2log(c_ϱL/4w)` carries `c_ϱ`" |
| Lemma F, Appendix `app:decouple` | "window-free outright" |
| Appendix `app:hls`, `C_HLS = 16` | Gallagher boxcar, unrelated to `φ` |

**Nothing outside A1–A6 above is a smoothness consumer.** Independently
confirmed by grep: `\varphi''` occurs at exactly four lines in the whole file
(1178, 1321, 1667, 4023), and `(\varphi^2)'` at four (2470, 4004, 4023, 4282).

---

## 4. Alpöge–Furman (released successor, arXiv:2608.13637)

**The released statements carry the same hypotheses, stated the same way.**
AF line 230–232:

```
since ∥ϕ∥₁ ≤ L, ∥ϕ′∥₁ ≪_χ 1, ∥ϕ″∥₁ ≪_χ 1 (the (√ψ)^{(j)}(u/L)·L^{−j} contribution
being ≪ L^{1−j} on the bulk).
Here and below, C_χ := ∥(ϕ²)″∥₁ ≪_χ 1.
```

So: both norms, both stated `≪_χ 1`, exactly matching §7.1. Their `C_χ` plays
the source's `c_ϱ/w` role verbatim ((5.3) ≡ (2.17); `Θ₀` ≡ `Ψ₀`).

**Where each occurs, and the slack** (AF's own numbering; the article cites AF
Prop 4.3 for `lem:tail` and AF Prop 4.2 for `lem:trace`):

| AF ref | line | power of `C_χ` | against | tolerance |
|---|---|---|---|---|
| (2.8) envelope | 227 | linear (`‖ϕ″‖₁`) | — | qualitative |
| (5.3) `ϑ(r)` | 457 | linear | — | definitional |
| `Θ₀`, `∫ϑ|r|` | 464 | **`log C_χ`** (exact equality) | `≪ log L` | any `C_χ = L^{O(1)}` |
| `∫ϑ² ≤ 8L` | 464 | **none** | — | unbounded |
| Prop 4.2 (trace) | 385 | **squared** | `T^{1/2}L²` vs `o(TL)` | `C_χ = o(T^{1/4})` |
| Prop 4.3 (tail) | 413 | **squared** | `T^{-1/2}` vs `o(1)` | `C_χ = o(T^{1/4})` |
| Prop 5.2 `E₁` | 541 | **linear** | `Θ₀L³B²` | `C_χ = o(L²/log L)` |
| Prop 5.2 `E₂` | 584 | **linear** | `Θ₀L³B²l` | **`C_χ = o(L/log L)`** ← binding |
| Remark 4.4 | 424 | — | "The `C²` smoothing is **necessary**" | qualitative |
| §7.2 sharpness ceiling | 935–951 | `∫|r″|` of a *different* function `r` (the pair-correlation form factor, not `φ`) | `|r′(1)| + ∫|r″| < 8.2` | out of scope |

**Verdict: AF's machinery is K-BOX-SAFE at every step**, with a binding
tolerance `‖(φ²)''‖₁ = o(log T / log log T)`. `√L`-growth uses `√L` of that.

**Consistency note.** AF's Prop 5.2 as *stated* (line 502) claims
`O_χ(N log L/L²)`, one power of `L` better than its own `E₂` bound at line 584
delivers; AF's Remark 6.1 rate (`c_ψ log log T / log T`) agrees with `E₂`, so
the `L²` in the statement looks like a typo. **Immaterial here**: the article
does not inherit it — (G1) re-derived `E₁`, `E₂` from the source's proof under
the blind protocol and reached `c_ϱ L³ l² Ψ₀ log T` independently, twice.

---

## 5. Repository appendices

**`experiment-5.4/BRIEF.md` §5.5 (frozen article Appendix B.6)** — the import
specification, and the clearest statement of what Lemma 5.4 needs:

> *What Lemma 5.4 needs* is exactly two inputs: **(a)** an envelope
> `|φ̂(r)| ≤ ψ(r)` with `ψ` integrable and decaying … **and the decay branch is
> stronger than the `r^{−2}` the proof needs** — and **(b)** a *pointwise*
> bound `|ν(τ)ν(τ′)| ≤ B²` on the relevant region.

**"the `r⁻²` the proof needs"** — i.e. Lemma 5.4 needs `(φ²)'' ∈ L¹`, with no
size condition attached in the specification. Confirmed by §4 above (`Ψ₀`
logarithmic, `E₁`/`E₂` linear).

**`experiment-5.4/BRIEF.md` §5.6** reproduces A.2–A.4 verbatim; A.2 (`I_b`) and
A.3 are the *only* places `C_ϱ = 2e^{9/2}/I_b` is produced, and both are
Channel-A, i.e. wholly replaced under a K-box.

**`family-theorem-draft.md`** — Appendix B is "Conductor-uniform archimedean
estimates" and Appendix A is "The Gevrey strip bound"; neither carries a
second-derivative `L¹` hypothesis. Grep for `varphi''`, `phi''`, `(φ²)''`,
`C^2`, Euler–Maclaurin, Riemann sum returns nothing in the draft's appendices.

---

## 6. UNCLEAR items — genuine preconditions, none about the *size* of `‖φ''‖₁`

**U1. Is the K-box actually `C²`, or only `φ' ∈ BV`?**
`‖φ''‖₁ ≈ 2.8√K` is quoted as a finite number, which is consistent with
*either* `φ'' ∈ L¹` (so `φ ∈ C^{1,1} ⊂` the `C²_c` closure) *or* `φ''` being a
**measure** with total mass `2.8√K` and `φ ∉ C²`. The distinction is
load-bearing at exactly two points: source Prop 2.1 / Appendix A require
`f, g ∈ C²_c(ℝ)` (with `k'' = f'' ∗ g̃` **continuous**), and AF line 173
requires `F ∈ C²_c(ℝ)`. Both are qualitative but neither is vacuous.
**What is missing:** a statement of the K-box's regularity class. If `φ''` is a
measure, the explicit formula must be re-licensed — routinely, by mollifying at
scale `η → 0` and passing to the limit (the envelope, the frame identity and
every error bound are stable under this), but the argument has to be written.
If the K-box is a `K`-fold self-convolution / B-spline of order `K ≥ 4`, it is
`C^{K−2}` and this item closes immediately.
**Verdict: UNCLEAR pending the K-box's definition — expected to close trivially.**

**U2. Does the K-box's envelope beat `X^{1/2} = q^{λ/2+o(1)}` at `D₀ ≍ L`?**
This is the *real* obligation (§3.1, A1), and it is **not** on §7.1's list.
Nothing in this audit verifies it. The claim in the task — linear tail margin
`D₀ ≍ L` — would be a strict improvement on the Gevrey window's `D₀ ≍ l²`, but
it needs its own Lemma with an explicit constant, and condition A7 needs
restating in that constant.
**What is missing:** the K-box analogue of `lem:gevrey` (A.3) and of
`lem:tail`/`cor:tail`, plus the recomputed `q₀(ε₀)`.
**Verdict: UNCLEAR — this is the audit's principal open item, and it is the
thing the K-box is *for*.**

**U3. Plateau normalization and the two `O(1)` constants that depend on it.**
Outside this audit's declared scope, but flagged because a K-box need not have
a flat top:
- `a = L⁻¹∫φ²`. Consumed as `1/a ≤ 2`, i.e. **`a ≥ 1/2`** — condition A3
  (`family-theorem.tex:377–379`) and `lem:tail` Step 1 (`1200–1206`). The flat
  top gives `a ∈ [1−2w/L, 1] → 1`; the MT variant gives `a → 0.9187`
  (D.7, `4315–4325`). A `K`-fold self-convolution has `a` bounded away from `1`
  and possibly below `1/2` depending on normalization. **If `a < 1/2`, A3 fails
  as written** and the factor `2` in `‖Ê_χ‖₁ ≤ 2‖E_χ‖₁/L²` must be replaced by
  `1/a`. Cheap to fix, but it is a real check.
- `‖φ'‖₁ = ‖(φ²)'‖₁ = 2` *exactly* (A5 above, item (G3)). This holds iff `φ` is
  nonincreasing in `|u|` with `φ(0) = 1`. The task's premise retains monotone
  ramps, so this should hold — **but if "K-box" means `K` tiled boxes rather
  than a `K`-fold convolution, `φ` is not unimodal and `‖(φ²)'‖₁ ≫ 2`.** The
  constant `2` propagates into the `16π` of condition A8.
**Verdict: UNCLEAR pending the K-box's normalization — both items cheap to
check, neither an obstruction in principle.**

---

## 7. Refuted finding (recorded per the repo's hostile-verification rule)

**R1 — REJECTED.** One sweep reported that `family-theorem.tex:4023`
mis-identifies the B.6 envelope's `c_ϱ`, arguing that since `ψ` bounds `φ̂`,
its `r⁻²` branch constant "should be `‖φ''‖₁ = 10.43`, not
`‖(φ²)''‖₁ = 31.3`".

**This is wrong, and the article is right.** Source (2.17) bounds the
**maximum** of `|φ̂(r)|` and `|Φ(r)|` by the single `ψ`, and source (2.13)
gives `‖φ''‖₁ = 2‖ϱ''‖₁/w` and `‖(φ²)''‖₁ ≤ c_ϱ/w` with
`c_ϱ := 4‖ϱ'‖_∞ + 4‖ϱ''‖₁ ≥ 4‖ϱ''‖₁ = 2w‖φ''‖₁`. So `c_ϱ/w` dominates both, and
it is precisely the `(φ²)''` bound — the larger of the two. The article's
note at 4023 ("which there is `‖(φ²)''‖₁` and not the `2/3` of A.3") is
correct as written. The sweep's "independent confirmation" via
`∫₀^∞ min{L, 2/r, c_ϱ/(wr²)} dr = 4 + 2log(c_ϱL/4w)` does not discriminate:
that identity holds for whatever constant sits in the third branch.

*Consequence for the audit:* the operative Channel-B constant for the K-box is
`‖(φ²)''‖₁`, not `‖φ''‖₁`. The task quotes `‖φ''‖₁ ≈ 2.8√K`; **the companion
`‖(φ²)''‖₁` must be computed for the K-box too**, and it is the one A4's
tolerance applies to. For the current window the ratio is `31.3/10.43 = 3.0`;
if the K-box's ratio is similar, `‖(φ²)''‖₁ ≈ 8.4√K`, still `≍ √L`, and A4's
verdict is unchanged.

Two further sweep observations I did **not** adopt as findings, having checked
them: (i) that line 1162's "only some `c_ϱ > 0` enters the theorem's shape" is
"false" — it is true of the asymptotic statement and the article's own Table 2
already prints the effective-threshold dependence, so there is no error; (ii)
that Table 5's (G1) cell is "internally inconsistent" — it says B.6 sees the
window "through the envelope `ψ` … and `Ψ₀ … carries `c_ϱ`, not `C_ϱ`", which
is the correct two-channel statement, not a contradiction.

---

## 8. Summary table

`√L` growth means `‖φ''‖₁, ‖(φ²)''‖₁ ≍ √K ≍ √L ≍ (log q)^{1/2}`.

| # | Location | Quantity | Power | Role / what it feeds | Verdict | Margin at `√L` growth |
|---|---|---|---|---|---|---|
| S1 | source (2.1), Prop 2.1, App. A | `‖φ''‖₁` | linear | admissibility of Weil's formula; convergence of `Σ_ρ` | **K-BOX-SAFE** | unbounded (qualitative) |
| S2 | source Lemma 2.2; article `lem:ranktrace`, `4265` | `φ'' ∈ L¹` | — | validity of Poisson summation; **identity is exact, no error term** | **K-BOX-SAFE** | unbounded |
| S3 | source (2.17)–(2.18); AF 457–464; article `Ψ₀` | `c_ϱ = ‖(φ²)''‖₁` | **`log c_ϱ`** | `Ψ₀ = 4+2log(c_ϱL/4w)`; `∫ψ|r|`; `∫ψ² ≤ 8L` (no `c_ϱ`) | **K-BOX-SAFE** | `Ψ₀` grows `19.7 → 22.4` (+14%); tolerates `c_ϱ = q^{o(1)}` |
| S4 | source **Prop 4.2**; AF **Prop 4.3** | `C₁ = ‖φ''‖₁` | **squared, bare** | `θ₀`, trace norm of far-zero block `E` | **K-BOX-SAFE for source/AF** | `C₁ = o(T^{1/4})`; `√log T` vs `T^{1/4}` |
| S4′ | same, ported to polylog height | — | — | — | **not a consumer of the article** — fatal for *every* `r⁻²` window (`D₀⁻² ≤ (log q)^{-2(2+ε₀)}` vs `X^{1/2} = q^{λ/2}`); already replaced | — |
| S5 | source **Lemma 5.4** `E₁`,`E₂`; AF Prop 5.2 | `c_ϱ` | **linear** | lattice- and `I`-truncation errors | **K-BOX-SAFE** | AF regime: `c_ϱ = o(L/log L)` |
| S6 | source Prop 5.3 | `c_ϱ` | squared | `O(log L/T)` per diagonal entry | **K-BOX-SAFE** | full power of `T`; moot (article's `lem:trace` is window-free) |
| S7 | source Prop 5.5–5.7, §7.1's Prop 5.6 | `∫Φ²\|x\|`; `\|(φ²)'\|₁ ≤ 2` | log; linear-exact | `M[·,·]` errors | **K-BOX-SAFE** | as S3; first derivative only |
| S8 | source §7.1, (7.2) | both norms | — | "implied constant depend[s] on the window only through the norms listed" | **K-BOX-SAFE** | `≪ 1` is a stating convenience, not a requirement |
| A1 | article `lem:tail`, `cor:tail`, **A7** (`393`, `1169`, `1336`, `1359`) | `C_ϱ` (Channel A, **not** `‖φ''‖₁`) | **squared, bare** | `θ₀ < 1`; the **binding** admissibility condition; `q₀` | **RE-DERIVATION REQUIRED** (U2) | any `C = e^{o(l)}`; `√L` costs `q₀: 10^{169.4}→10^{194.8}` (`ε₀=1`), `10^{77.1}→10^{89.9}` (`ε₀=2`) |
| A2 | article `lem:trace` Step 1 (`1407`) | `C²_c` class | — | explicit formula | **K-BOX-SAFE** in size; **UNCLEAR** on class (U1) | — |
| A3 | article `lem:trace` Step 2 (`1442`) | envelope constant | linear/sq. | `O(log L/T)` per entry | **K-BOX-SAFE** | `o(T·l) = o((log q)^{3+ε₀})` |
| A4 | article App. **B.6** / (G1) (`2649`, `3364`, `3468`, `3487`) | `c_ϱ = ‖(φ²)''‖₁` | **linear** (+ log in `Ψ₀`) | `E₁ + E₂ ≪ c_ϱ L³l²Ψ₀ log T`; ratio `(2+ε₀)(loglog q)²(log q)^{-(2+ε₀)}` | **K-BOX-SAFE** | **`c_ϱ = o((log q)^{2+ε₀}/(loglog q)²)`** — `√L` leaves `(log q)^{2.5}/(loglog q)²` spare at `ε₀=1`; error inflates by `≈4.4×` |
| A5 | article (G3) (`2470`, `4004`, `4282`) | `‖(φ²)'‖₁ = 2` exactly | linear | `\|Φ(x)\| ≤ 2/\|x\|`; `D`'s error `O(L²log L)` | **K-BOX-SAFE** given unimodality (U3) | first derivative; out of declared scope |
| A6 | article `lem:diag` (`1667`) | both norms, `≪ 1` | — | asserted admissibility, nothing carried downstream | **K-BOX-SAFE** | editorial reword required |
| — | article Riemann sum (`1452`) | — | — | uses monotonicity of `µ_κ`, not `φ` | **not a consumer** | — |
| — | Euler–Maclaurin | — | — | **does not occur** anywhere in the article | **not a consumer** | — |
| — | Lemma F, `app:decouple`, `app:hls`, `lem:offdiag`, `lem:chars`, (R1)/(R3)–(R6) | — | — | window-free (Table 5, `4255–4295`) | **not consumers** | — |

---

## 9. Recommendation

### 9.1 On the question as asked: the K-box's `‖φ''‖₁` is not an obstruction

**The Ingham window is not required on `‖φ''‖₁` grounds.** Every consumer of
`‖φ''‖₁` or `‖(φ²)''‖₁` in the source, in AF, and in the article tolerates
`√L` growth, with the tightest margin being **two and a half spare powers of
`log q`** (A4) and the next tightest a full power of `T` (S4, S6). The `≪ 1` in
§7.1 is a convenience for stating one uniform implied constant, not a
structural requirement; the source itself leaves `1 ≤ w ≤ L/8` free, and
`‖φ''‖₁ ≍ 1/w`, so `w ≍ L^{-1/2}` — precisely `‖φ''‖₁ ≍ √L` — is inside the
source's own declared parameter range at a main-term cost of `O(L^{-3/2})`.

**Sharpest tolerated growth, per consumer** (the borderline cases requested):

| consumer | sharpest `‖(φ²)''‖₁` growth tolerated |
|---|---|
| **A4** (article B.6, `E₁+E₂`) — **the binding one** | `o( (log q)^{2+ε₀} / (log log q)² )`, i.e. `o(T/(log log q)²)` |
| S5 in AF's `T→∞` regime | `o(log T / log log T)` |
| S4 / S6 (source Prop 4.2, 5.3) | `o(T^{1/4})` |
| A3 (article `lem:trace` Step 2) | `o((log q)^{3+ε₀})` |
| S3 (`Ψ₀`) | `q^{o(1)}` |
| S1, S2, A5, A6 | unbounded / not size-dependent |

`√L = (log q)^{1/2}` is comfortably inside every one.

### 9.2 But the K-box cannot be adopted on this audit alone

The audit's headline is not "yes"; it is **"the hypothesis you were worried
about is the wrong one."** Three things must happen first:

1. **(U2, principal)** Prove the K-box analogue of `lem:gevrey`/A.3: an
   explicit envelope `|φ̂_K(r − iy)| ≤ e^{L|y|/2} E_K(|r|)` with an explicit
   constant, and re-run `lem:tail` Steps 2–4 on it. Steps 1, 3, 4 port
   unchanged given monotonicity of `E_K`. Then **restate condition A7 in the
   K-box's constant and recompute `q₀(ε₀)`.** The claimed payoff — `D₀ ≍ L`
   instead of `D₀ ≍ l²` — also relaxes A6 and improves the `2(1 + 2D₀/T)`
   buffer charge in A8 from `(log q)^{-ε₀}` to `(log q)^{-1-ε₀}`, which is
   worth having on its own.

2. **(U1)** State the K-box's regularity class. If `φ''_K` is a measure rather
   than an `L¹` function, license the explicit formula by mollification.

3. **(U3)** Compute the K-box's `a = L⁻¹∫φ²` and check `a ≥ 1/2` (condition
   A3), and confirm unimodality with peak `1` so that `‖(φ²)'‖₁ = 2` exactly
   (item (G3), and the `16π` of A8).

Additionally, **compute `‖(φ²)''_K‖₁`, not just `‖φ''_K‖₁`** — per refuted
finding R1, the operative Channel-B constant is the `(φ²)` one, and for the
current window it is `3.0×` larger.

### 9.3 If the K-box's own envelope obligation (U2) cannot be discharged

Then **the Ingham window does not rescue the situation either.** An
`O(1)`-second-derivative window supplies only an `r⁻²` envelope, and §3.1 shows
that at `T = (log q)^{2+ε₀}` such an envelope fails the tail bound by a power
of `q` — this is exactly what source Remark 7.2(iii) named as the obstruction
to the conductor aspect, and exactly why Appendix A exists. The choice is
therefore **not** "K-box vs. Ingham"; it is **"K-box vs. the incumbent
Gevrey-2 flat-top"**, and the incumbent already has its envelope obligation
discharged, Lean-certified in part (A.5: 70 declarations, 69 closed), and its
thresholds computed.

**Bottom line: adopt the K-box if and only if U2 is discharged with an explicit
constant. Do not adopt it on the strength of `‖φ''‖₁` being `O(1)` in the
Ingham window — that quantity is not what gates anything here.**

---

*Audit performed by direct reading of the primary sources; two parallel sweeps
(article-tex, AF-PDF) cross-checked against the reader's own pass, with one
sweep finding refuted (§7). No file other than this one was modified.*
