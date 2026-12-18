# VERIFICATION OF RECORD — the Lemma 5.4 majorant matching

**Status: this is the verification of record for [ARTICLE]'s former open
analytic item (G1)** — the matching of [SOURCE]'s Lemma 5.4 (End effects) to
the family setting, i.e. the replacement of Lemma 5.4's constant pointwise
hypothesis `|ν(τ)ν(τ′)| ≤ B²`, `B = l + 4√X`, by the family-averaged
function-valued majorant `|W(τ,τ′)| ≤ B̄(τ)B̄(τ′)`, `B̄(τ)² = avg_χ ν_χ(τ)²`.

**Verdict: CLOSES**, subject to three conditions, all repairable and all
stated in §8.3 with the way each is met.

This document is a *consolidation*, not a fourth derivation. It is built from
three sealed inputs — two independent blind solutions and a blind adjudication
— by the rule stated in §0.2. Its spine is solution X's line-by-line
certificate; its diagnosis of the accounting conflict is solution Y's; every
point at which X and Y disagreed is resolved as the adjudication ruled, and
the one error the two solutions shared is corrected here.

---

## 0. What this document is, and where it comes from

### 0.1 Protocol provenance

The experiment was pre-registered and run sealed. The record:

| stage | date | artefact |
| --- | --- | --- |
| Frozen task brief committed *before any run*, identical for both solvers (854 lines; notation-collision table; honest source gaps `T₀`, `x₀`, `c_ϱ`) | 15 Aug 2026 | commit `14e8091`, `experiment-5.4/BRIEF.md` |
| **Solver A** run, sealed: zero mathematical content returned to the coordinator, not even the verdict (1150 lines) | 15 Aug 2026, evening | `experiment-5.4/opus/RESULT.md` |
| **Solver B** run on the identical frozen brief, launched without anyone reading solver A's directory (847 lines) | 17 Aug 2026 | `experiment-5.4/fable/RESULT.md` |
| **Blind adjudication** by a third agent, given the brief and the two solutions as `X` and `Y` with no model labels; comparator recomputed every load-bearing step from the brief's verbatim source material *before* consulting either solution's conclusions | 17 Aug 2026 | `experiment-5.4/blind/X.md`, `blind/Y.md`, `COMPARISON.md` |
| **Model reveal — after grading was written and fixed**: `X` = Opus, `Y` = Fable | 17 Aug 2026, ~12:45 | `WORKLOG.md`, seal-lift entry |

Two integrity notes belong in the record. (i) Solver B was first launched
without an explicit `model=` parameter (inheriting the session model, which
was not auditable from inside the session); it was stopped before it wrote
any output — it had read the brief only — its directory was cleaned, and it
was relaunched with `model="fable"` stated explicitly. No seal was
compromised. (ii) The blind comparator was itself a fresh Fable agent working
from the labels `X`/`Y` alone; the reveal was applied to the grades only after
they were written.

Grades from the blind adjudication: **X (Opus) A−** — the more complete
certificate; **Y (Fable) B+** — the sharper diagnostician. Its closing
sentence sets this document's brief: *"the correct disposition uses X's
derivation with Y's diagnosis."*

Throughout, both labels are carried: **X (Opus)** and **Y (Fable)**.

### 0.2 Editorial rules obeyed in building this document

1. All mathematics is copied or adapted from `blind/X.md`, `blind/Y.md` and
   `COMPARISON.md`. **No new derivation was performed here.**
2. Where the three documents disagree, `COMPARISON.md`'s adjudication (its
   §3, and Task 2) wins, without exception.
3. Solution X's line-by-line pass is the spine, because it walks every
   displayed inequality of Lemma 5.4's proof in the order printed, computes
   `c_ϱ ≤ 31.3` explicitly, and answers every checklist item of the brief.
4. It is corrected at the adjudicated points, and Y's two unique verified
   catches are incorporated at their proper places (§6.2, §7).
5. The one error the two solutions shared — an understatement of the
   literal-envelope counterfactual by a factor `L` — is fixed in §6.4.
6. Nothing outside `experiment-5.4/` was read into this document as
   mathematics, and no file outside `experiment-5.4/` was edited.

---

## 1. Setup, conventions, and the two majorants

*(Spine: X §1. Y's §1.1 agrees on every item.)*

### 1.1 Objects and size relations

```
q prime, q → ∞;   ε₀ > 0 fixed;   T := (log q)^{2+ε₀};
ℓ := log(qT/2π) = log q + (2+ε₀) log log q − log 2π = (1+o(1)) log q;
λ = λ(q) := 1 − 1/log log q;   L := λℓ;   X := e^L;
I := (T, 2T];   I′ := (T − D₀, 2T + D₀],   D₀ = (3λ/8)²(1+ε₀/4)² ℓ²;
h := 2π/L;   τ_k := T + kh;   d := ⌊LT/2π⌋ = ⌊T/h⌋;
K, K_∞ = LΦ(τ−τ′), K_out = K_∞ − K  as in (5.5);  Φ := the transform of φ²;
a := L^{−1}∫φ²,  b := L^{−1}∫φ⁴;
W(τ,τ′) := avg_χ[ν_χ(τ)ν_χ(τ′)],   avg_χ := (q−2)^{−1}Σ_{χ≠χ₀}.
```

The size relations used repeatedly:

```
(S1)  L ≍ ℓ ≍ log q                       (λ → 1),
(S2)  log T = (2+ε₀) log log q;  log ℓ = log log q + o(1),
(S3)  D₀ ≍ ℓ²,  so D₀/T ≍ (log q)^{−ε₀} → 0,
(S4)  1/h = L/2π ≍ ℓ,   d ≤ LT/2π,
(S5)  ℓ/L = 1/λ → 1, hence L^a ℓ^b ≍ ℓ^{a+b} for fixed a, b.
```

**(S2) is the single most consequential arithmetic fact in the whole
verification**, and both solvers found it independently. In [SOURCE]
`log T = l + log 2π ≍ l`, so [SOURCE] freely writes `l` where its own proof
produced `log T`. In the family `log T = (2+ε₀) log log q` while `ℓ ≍ log q`:
**different orders**. Every occurrence of `l` in Lemma 5.4's proof must
therefore be audited for which of the two it really is. There is exactly one
such occurrence and it is `log T` (§4.3) — a *gain* of `≍ log q / log log q`
over the naive transcription.

### 1.2 The envelope `ψ` — first correction (C1 = X's C1 = Y's (C-b))

Two candidate envelopes are in play:

* **(2.17)**: `ψ_A(r) := min(L, 2/|r|, c_ϱ/(w r²))`, `c_ϱ := 4‖ϱ′‖_∞ + 4‖ϱ″‖₁ ≥ 4`,
  with (2.18) `Ψ₀ := ∫₀^∞ψ_A = 4 + 2 log(c_ϱ L/4w) ≪ log L`.
* **B.6(a) literal**: `ψ_B(r) := ‖φ‖₁ (≤ L)` for `|r| ≤ 1`, Gevrey branch
  `C_ϱ(1+w|r|)|r|^{−1}e^{−(2/3)√(w|r|)}` for `|r| > 1`, `C_ϱ ≤ 2.6·10⁴`.

**They are not interchangeable, and the difference is a full factor `L`.**
For `ψ_B` with `w = 1`,

```
∫₀^∞ ψ_B = ‖φ‖₁ + O(C_ϱ) = L + O(C_ϱ) ≍ L,      (L − 2w ≤ ‖φ‖₁ ≤ L)
```

whereas `∫₀^∞ψ_A = Ψ₀ ≪ log L`. `ψ_B`'s flat branch runs to `|r| ≤ 1`, but
`|φ̂(r)| ≤ 2/|r|` already holds from `|r| ≥ 2/L` onwards; `ψ_B` throws away the
whole range `2/L ≤ |r| ≤ 1`, whose `ψ_A`-mass is `2 log(L/2)` and whose
`ψ_B`-mass is `≈ L`. Since **`Ψ₀` enters `E₁` and `E₂` linearly**, the literal
envelope costs a factor `L/log L ≍ log q/log log q` in both end effects
(counterfactual in §6.4). *Both solvers found this independently; the
comparator confirmed it by recomputation.*

**The repair is legitimate and costs nothing.** [ARTICLE]'s window is
`φ(u) = ϱ_B((L/2 − |u|)/w)` with `ϱ_B(x) = I_b^{−1}∫₀^x h(t)h(1−t)dt`,
`h(t) = e^{−1/t}1_{t>0}` — which is `C^∞`, nondecreasing, `0` on `(−∞,0]`,
`1` on `[1,∞)`, i.e. exactly a legal profile `ϱ` in the sense of [SOURCE]
§2.2 (which asks only for `ϱ ∈ C³` nondecreasing with those two boundary
conditions). Hence **(2.13), (2.14), (2.16), (2.17), (2.18) apply verbatim**
to [ARTICLE]'s window. The `2/|r|` branch is free: it comes from
`‖φ′‖₁ = 2`, which holds for any taper (2.12) with monotone profile, since
`φ` rises monotonically from 0 to 1 and falls back (Y §1.3.1).

The constant is *computable from the brief's own data* — adjudicated in X's
favour (COMPARISON §3.3; Y carried it symbolically as `c_B`, "not determined
by the brief", which the adjudication calls safe but unnecessary):

```
‖ϱ_B′‖_∞ = I_b^{−1} max_{0<x<1} e^{−1/x−1/(1−x)} = e^{−4}/(7.0299·10^{−3}) = 2.6053…,
‖ϱ_B″‖₁  = 2‖ϱ_B′‖_∞ = 5.2106…        (ϱ_B′ rises from 0 to its max and falls back),
c_ϱ = 4‖ϱ_B′‖_∞ + 4‖ϱ_B″‖₁ = 31.26…  ≤ 31.3.
```

*(The comparator verified both norms, including the unimodality of `ϱ_B′`
that gives `‖ϱ_B″‖₁ = 2‖ϱ_B′‖_∞`.)* Taking `w = 1` (permitted by (2.11) once
`L ≥ 8`):

```
(E)   ψ(r) := min{ L, 2/|r|, c_ϱ/r², C_ϱ(1+|r|)|r|^{−1}e^{−(2/3)√|r|} },
      Ψ₀ = ∫₀^∞ ψ ≤ 4 + 2 log(c_ϱL/4) = 2 log L + 8.11… ≤ 2 log L + 9,
      ∫_Δ^∞ ψ ≤ min(Ψ₀, c_ϱ/Δ)      for every Δ > 0.
```

Every `ψ`, `Ψ₀`, `c_ϱ` below is this one. The stretched-exponential branch is
**never needed** for the closure: the `c_ϱ/r²` branch alone absorbs the
growing weight (§2.12, §2.17 below). It is used at exactly one place, the
`D₀`-margin remark of §6.3. B.6's assertion that the growth "is absorbed by
the stretched-exponential envelope" is therefore true but over-strong.

### 1.3 The majorant `B̄`, made explicit

Lemma F(iv), for every `τ ∈ ℝ`, `q ≥ 5` prime, `2 ≤ X < q/2`:

```
B̄(τ) ≤ (1/2π)( log(q(2+|τ|)/2π) + 5 ) + (1/π)(1 + 1/(q−2))^{1/2} √(L(L+2)).
```

With `T ≥ 1`, `log(q(2+|τ|)/2π) ≤ ℓ + log(2 + |τ|/T)` and `√(L(L+2)) ≤ L+1`:

```
(B̄)   B̄(τ) ≤ 0.15916(ℓ + log(2+|τ|/T)) + 0.31831 λℓ + 1.12
            ≤ 0.4775 β(τ) + 1.12 ≤ ½ β(τ)   for ℓ ≥ 51,
       β(τ) := ℓ + log(2 + |τ|/T).
```

Hence, once `q ≥ q₀ := e^{51}` and `X < q/2` (B.4 — which genuinely depends on
`ε₀`; B.4's own warning is that the `X < q/2` criterion fails for
`log q ∈ [8,32]` at `ε₀ = 2`):

```
(M)   |W(τ,τ′)| = |avg_χ[ν_χ(τ)ν_χ(τ′)]| ≤ B̄(τ)B̄(τ′) ≤ ¼ β(τ)β(τ′),
(M1)  on I  (|τ| ≤ 2T):   β ≤ ℓ + log 4,   B̄ ≤ 0.478 ℓ,  and B̄_I² ≤ 0.229 ℓ²,
(M2)  on |τ| ≤ 4T:        β ≤ ℓ + log 6,   B̄ ≤ 0.51 ℓ,
(M3)  on |τ| ≥ T:         β ≤ ℓ + log(2+|τ|/T) ≤ ℓ + log(3|τ|/T).
```

`(M1)` is the exact analogue of "`|ν|,|ν′| ≤ B` on `I`"; `(M2)`, `(M3)` are
the exact analogues of "`|ν_X(τ)| ≤ B` for `|τ| ≤ 4T`" and
"`|ν_X(τ)| ≤ B + log⁺(|τ|/4T)`" of (5.4). **The whole substitution is: `B` is
replaced by `≈ ℓ/2` on bounded ranges, and `B + log⁺(·)` by `≈ ½(ℓ + log(·))`
on the unbounded range.** No `√X` survives anywhere in the size bookkeeping.

The sharp form `B̄_I² ≤ 0.229 ℓ²` in (M1) is Lemma F(iv)'s own numerical
constant (X §2.3 remarks on it, Y's (F3) uses it). The spine below carries the
cruder `¼β²` to keep constants uniform; the **final statement of §8 is written
with `B̄_I² ≤ 0.229 ℓ²`**.

### 1.4 Constants carried

`c_ϱ ≤ 31.3` (the [SOURCE] `c_ϱ` of (2.13) — **not** [ARTICLE]'s Gevrey
exponent constant `2/3`; notation collision noted in the brief §3.1);
`C_ϱ ≤ 2.6·10⁴` (Gevrey prefactor, used only in §6.3); `a, b ∈ [1 − 2w/L, 1]`;
`w = 1`; `q ≥ q₀(ε₀)` with `q₀` large enough that (a) `2 ≤ X < q/2` (B.4),
(b) `ℓ ≥ 51`, (c) `L ≥ 8`, (d) `X ≥ x₀` for (5.1).

---

## 2. Line-by-line pass through Lemma 5.4

*(Spine: X §2.0–§2.19, the displays taken in the order printed. Y's
independent P0–P17 decomposition assigns the same status to every step; where
Y's label differs it is given in brackets. No display **fails**.)*

**§2.0 The statement.** `tr G̃² = M + O(L l log l (l² + X))`.
**MODIFIED.** In the family the object is `avg_χ tr G̃_χ²`, the main term is
`M̄ := ∬_{I×I}Φ(τ−τ′)²W(τ,τ′)dτdτ′`, the error loses its `X` and acquires the
corrected logarithm:

```
avg_χ tr G̃_χ² = M̄ + O( c_ϱ L ℓ² (log L)(1 + log T) ).
```

`X` disappears — the whole point of (R2) — and the `l` of `L l log l` is
`log T`, not `ℓ`. [Y: P0, P17.]

**§2.1 The split.** `E₁ := ∬_{I×I}(K²−K_∞²)W`, `E₂ := ∬_{(I×I)^c}K²W`,
`∬_{I×I}K_∞²W = L²M̄`.
**SURVIVES — and it is this split, [SOURCE]'s, that must be used.** Pure
algebra plus `ℝ² = (I×I) ⊔ (I×I)^c` and `K² = K_∞² + (K²−K_∞²)`, applied to
the averaged integrand, licensed once each piece is absolutely convergent
(§5). **Correction (C2)**: B.6's own display `E₁ := ∬_{ℝ²}(K_d²−K_∞²)νν′`
is `∞ − ∞` and must not be used — see §6.1. [Y: P0, (C-a).]

**§2.2** `|K² − K_∞²| = |K_out||K+K_∞| ≤ 2aL²|K_out|`.
**UNCHANGED.** Kernel-only; rests on (5.7) (`|K|, |K_∞| ≤ aL²`, from
Cauchy–Schwarz and Lemma 2.2 `Σ_{k∈ℤ}φ̂(τ−τ_k)² = aL²`), properties of `φ`
alone, valid verbatim for [ARTICLE]'s Gevrey window by §1.2. [Y: P1.]

**§2.3** "`|ν|,|ν′| ≤ B` on `I` by (5.4)" — the first of the two flagged
places. **MODIFIED.** By (M)+(M1),

```
|W(τ,τ′)| ≤ B̄(τ)B̄(τ′) ≤ ¼(ℓ + log 4)² = (ℓ²/4)(1+o(1))     on I×I,
```

i.e. `B² ⟶ ¼(ℓ+log4)²`, sharper `B̄_I² ≤ 0.229ℓ²`. **On `I×I` the majorant is
again uniform**: `B̄` grows only logarithmically in `|τ|/T` and `|τ| ≤ 2T` on
`I`, so the growth contributes an additive `log 4`, not a factor. There is no
envelope integral against a growing weight in `E₁` **at all**. The `√X` of
`B = l + 4√X` is gone. [Y: P2.]

**§2.4** `|E₁| ≤ 2L²B²Σ_{k∉[0,d)}(∫_Iψ(τ−τ_k)dτ)²`. **MODIFIED:**

```
|E₁| ≤ 2aL² ∬_{I×I}|K_out| B̄(τ)B̄(τ′)
     ≤ 2L² Σ_{k∉[0,d)} ( ∫_I ψ(τ−τ_k) B̄(τ) dτ )²          [Tonelli, §5]
     ≤ ½ L² (ℓ+log4)² Σ_{k∉[0,d)} ( ∫_I ψ(τ−τ_k) dτ )².
```

The passage to the third line is where the **product structure** of the
majorant is essential: `|K_out| ≤ Σ_{k∉[0,d)}ψ(τ−τ_k)ψ(τ′−τ_k)` is a sum of
rank-one kernels and `B̄(τ)B̄(τ′)` is itself rank one, so each `k`-term
factorises into the square of a one-variable integral, exactly as in [SOURCE].
Had one tried to use `avg_χ ν_χ(τ)ν_χ(τ′)` directly *without* Cauchy–Schwarz
over the family, this step would not factorise. **This is the precise
technical reason (R2)'s "Cauchy–Schwarz over the family first" is not
optional.** [Y: P3.]

**§2.5 Lattice geometry.** `τ_{−j} = T − jh` so `dist(τ_{−j}, I) = jh`; and
`T + (d+1)h > 2T` since `d = ⌊T/h⌋`, so `τ_{d+1+j} ≥ 2T + jh`.
**UNCHANGED** — pure geometry, independent of `ν`. The two exceptional
indices `k = d` (with `τ_d ∈ I`, distance 0) and `k = d+1` are handled by
`∫_Iψ ≤ ∫_ℝψ = 2Ψ₀`. [Y: P4.]

**§2.6** `∫_Δ^∞ψ ≤ min(Ψ₀, c_ϱ/(wΔ)) ≤ min(Ψ₀, c_ϱ/Δ)`.
**UNCHANGED** with the envelope (E) and `w = 1`. **This is the only decay
property of `ψ` that `E₁` uses**, and it is a property of the `c_ϱ/r²`
branch; the Gevrey branch is not needed. [Y: P5.]

**§2.7 The lattice-tail sum.** With `j₀ := c_ϱ/(hΨ₀) = c_ϱL/(2πΨ₀) ≫ 1`:

```
2 Σ_{j≥1} min(Ψ₀, c_ϱ/(jh))² ≤ 2[ j₀Ψ₀² + (c_ϱ/h)²j₀^{−1} ] = 4c_ϱΨ₀/h ≤ 6c_ϱΨ₀/h,
2(2Ψ₀)² = 8Ψ₀² ≤ 10Ψ₀²,
⇒  Σ_{k∉[0,d)} (∫_I ψ(τ−τ_k)dτ)² ≤ 10Ψ₀² + (3/π)c_ϱΨ₀L = (3/π)c_ϱΨ₀L(1+o(1)).
```

**UNCHANGED** (no `ν` appears). *(If `j₀ < 1` the first bracket is empty and
`2(c_ϱ/h)²Σ_{j≥1}j^{−2} = (π²/3)(c_ϱ/h)² ≤ 3.3c_ϱΨ₀/h`, since then
`c_ϱ/h < Ψ₀`.)* **Named logarithm: `Ψ₀`, and `Ψ₀` only — entering linearly**,
`Ψ₀ ≤ 2 log L + 9`. The `Ψ₀²` term is subdominant because `Ψ₀ = o(L)`.
[Y: P6, whose own constants are `8Ψ₀² + (2/π)c_BΨ₀L`, inside this.]

**§2.8** `|E₁| ≪ L³B² log L`. **MODIFIED:**
`|E₁| ≤ ½L²(ℓ+log4)²·(3/π)c_ϱΨ₀L(1+o(1)) = (3c_ϱ/2π)L³ℓ²Ψ₀(1+o(1))`. [Y: P7.]

**§2.9** `|E₂| ≤ 2∫_{τ∉I}∫_{τ′∈ℝ}K²|νν′|`. **MODIFIED** to
`|E₂| ≤ 2∬_{τ∉I, τ′∈ℝ}K²B̄(τ)B̄(τ′)`. Uses
`(I×I)^c ⊆ ({τ∉I}×ℝ) ∪ (ℝ×{τ′∉I})` and the symmetry of both `K²` and
`B̄(τ)B̄(τ′)`; `W` is symmetric because `W = avg_χ ν_χ(τ)ν_χ(τ′)` with each
`ν_χ` real-valued (B.1(a)). [Y: P8.]

**§2.10** `K² ≤ aL²|K| ≤ L²Σ_{k<d}ψ(τ−τ_k)ψ(τ′−τ_k)` and the product display.
**MODIFIED**, `|ν_X| ⟶ B̄` in each factor; the rank-one structure of both
majorants again makes the double integral factorise term by term; `a ≤ 1` by
(2.14). [Y: P9, P10.]

**§2.11 Second factor, bounded range.** `τ_k ∈ [T,2T]`, `|τ′−τ_k| ≤ 2T` give
`|τ′| ≤ 4T`, so by (M2) `B̄(τ′) ≤ ½(ℓ+log6)`:

```
∫_{|τ′−τ_k|≤2T} ψ(τ′−τ_k)B̄(τ′)dτ′ ≤ ½(ℓ+log6)∫_ℝψ = Ψ₀(ℓ + log 6).
```

**MODIFIED**: `2Ψ₀B ⟶ Ψ₀(ℓ+log6)`. [Y: P11, first bullet, `≤ 1.02Ψ₀ℓ`.]

**§2.12 Second factor, unbounded range — the first growing-weight envelope
integral.** For `r := |τ′−τ_k| > 2T`: `|τ′| ≤ 2T + r ≤ 2r`, so
`2 + |τ′|/T ≤ 4r/T` and (M3) gives `B̄(τ′) ≤ ½(ℓ + log(4r/T))`. Then

```
∫_{|τ′−τ_k|>2T} ψ B̄ ≤ ∫_{2T}^∞ (c_ϱ/r²)(ℓ + log(4r/T)) dr
   = c_ϱ[ ℓ/(2T) + T^{−1}∫_2^∞ u^{−2}log(4u)du ]         (r = uT)
   = (c_ϱ/2T)( ℓ + 1 + log 8 ),
```

using `∫_2^∞u^{−2}log(4u)du = (log 8 + 1)/2`. **CONVERGES, with the claimed
size.** **Named logarithm: none new** — the growing weight integrates against
`c_ϱ r^{−2}` to a *constant* multiple of `1/T`; it produces no logarithm of
`L`, `ℓ`, `T` or `q`. In [SOURCE] this contributed `≪ B/T`; here `≪ c_ϱℓ/T`.
**This is the concrete verification of B.6's "the growth is absorbed by the
envelope" — and it is absorbed by the `c_ϱ/r²` branch alone.** [Y: P11,
second bullet, identical value.]

**§2.13 Second factor, total.** Uniformly in `0 ≤ k < d`:

```
F₂ := max_k ∫_ℝ ψ(τ′−τ_k)B̄(τ′)dτ′ ≤ Ψ₀(ℓ+log6) + (c_ϱ/2T)(ℓ+1+log8)
    = Ψ₀ℓ(1+o(1)) ≤ 2Ψ₀ℓ.
```

**MODIFIED**: `3Ψ₀B ⟶ 2Ψ₀ℓ`. **Named logarithm: `Ψ₀`.** [Y: P11 total,
`≤ 1.1Ψ₀ℓ`.]

**§2.14** `Σ_{k<d}∫_{τ∉I}ψ(τ−τ_k)B̄(τ)dτ = ∫_{τ∉I}B̄(τ)σ(τ)dτ`,
`σ(τ) := Σ_{k<d}ψ(τ−τ_k)`. **MODIFIED** (`|ν_X| ⟶ B̄`); a finite-sum/integral
interchange with nonnegative integrand. [Y: P12.]

**§2.15 The `σ` bounds.** For `τ ∉ I`, `Δ := dist(τ,I)`, the distances
`|τ−τ_k|` sorted increasingly are `≥ Δ, Δ+h, Δ+2h, …`, and `ψ` of (E) is
nonincreasing on `[0,∞)` (a min of nonincreasing functions), so

```
σ(τ) ≤ ψ(Δ) + h^{−1}∫_Δ^∞ψ ≤ ψ(Δ) + (L/2π)min(Ψ₀, c_ϱ/Δ),
σ(τ) ≤ d ψ(Δ) ≤ d c_ϱ/Δ².
```

**UNCHANGED** — pure lattice/monotonicity, no `ν`. [Y: P12.]

**§2.16 First factor, near range `Δ ≤ 2T` — the step that produces `log T`,
and the step [SOURCE] silently records as `l`.** If `τ ∉ I`, `Δ ≤ 2T`, then
`τ ∈ [−T,T] ∪ [2T,4T]`, so `|τ| ≤ 4T` and (M2) gives `B̄(τ) ≤ ½(ℓ+log6)`.
Splitting the `Δ`-integral at `Δ₁ := c_ϱ/Ψ₀`:

```
∫_{τ∉I, Δ≤2T} B̄σ ≤ ½(ℓ+log6)·2∫_0^{2T}[ψ(Δ) + (L/2π)min(Ψ₀, c_ϱ/Δ)]dΔ
   ≤ (ℓ+log6)[ Ψ₀ + (L/2π)(Ψ₀Δ₁ + c_ϱ log(2T/Δ₁)) ]
   = (ℓ+log6)[ Ψ₀ + (c_ϱL/2π)(1 + log(2TΨ₀/c_ϱ)) ],
log(2TΨ₀/c_ϱ) = log T + log Ψ₀ + log(2/c_ϱ) ≤ log T + log Ψ₀.
```

**MODIFIED.** **Named logarithms, two:** `log T`, produced by the upper limit
`2T` of the `Δ`-integral against the `c_ϱ/Δ` tail of `h^{−1}∫_Δ^∞ψ` — in the
family `log T = (2+ε₀) log log q`, **not** `≍ ℓ`; and `log Ψ₀`, produced by
the split point `Δ₁ = c_ϱ/Ψ₀`, bounded by `log log log q + O(1)`. [Y: P13,
which calls this "the single most consequential change of size in the whole
transfer".]

**§2.17 First factor, far range `Δ > 2T` — the second growing-weight envelope
integral.** For `τ ∉ I`, `Δ > 2T`: if `τ > 2T` then `τ = Δ + 2T < 2Δ`; if
`τ < T` then `|τ| = Δ − T < Δ`. Either way `|τ| ≤ 2Δ`, so
`B̄(τ) ≤ ½(ℓ + log(4Δ/T))` by (M3), and with `σ ≤ dc_ϱΔ^{−2}`, `d ≤ LT/2π`:

```
∫_{τ∉I, Δ>2T} B̄σ ≤ ∫_{2T}^∞ d c_ϱ Δ^{−2}(ℓ + log(4Δ/T))dΔ
   = d c_ϱ (ℓ + 1 + log 8)/(2T) ≤ (c_ϱL/4π)(ℓ + 1 + log 8).
```

**CONVERGES. Named logarithm: none new** — as in §2.12 the growth costs an
additive absolute constant, not a factor. This piece is *smaller* than
§2.16's by a factor `≍ log T`. [Y: P14.]

**§2.18 Collection for `E₂`.** `∫_{τ∉I}|ν_X|σ ≪ BLl` and
`|E₂| ≪ L²·Ψ₀B·BLl ≪ L³B²l log L`. **MODIFIED, with `l ⟶ log T` and
`B ⟶ ℓ/2`:**

```
∫_{τ∉I} B̄σ ≤ (c_ϱLℓ/2π)( 1 + log T + log Ψ₀ )(1 + o(1)),
|E₂| ≤ 2L²·F₂·∫_{τ∉I}B̄σ ≤ (c_ϱ/π) L³ℓ²Ψ₀(1 + log T + log Ψ₀)(1+o(1)).
```

The transcription `≪ BLl` is correct **in [SOURCE]**, where `log T ≍ l`; it is
**not** correct in [ARTICLE], where it over-counts by `ℓ/log T ≍
log q/log log q`. *(The comparator verified this against the verbatim proof:
the display `≤ 2B(Ψ₀ + c_ϱL log T)` precedes the `≪ BLl` transcription. Both
solvers identified it; the adjudication calls it "correct and decisive".)*
[Y: P15, P16.]

**§2.19** "Divide by `L²` and use `B² ≪ l² + X`, `log L ≤ log l`."
**MODIFIED.** `B² ≪ l² + X` is replaced by `sup_I B̄² ≤ 0.229ℓ²`, and **the
`X` term is deleted** — that was the disease and it is gone. `log L ≤ log ℓ`
survives since `L = λℓ`, `λ ≤ 1`. [Y: P17.]

**Summary.** Of the displays of Lemma 5.4's proof: `§2.2`, `§2.5`, `§2.6`,
`§2.7`, `§2.15` are **unchanged** (kernel- or geometry-only); `§2.0`, `§2.1`,
`§2.3`, `§2.4`, `§2.8`–`§2.14`, `§2.16`–`§2.19` are **modified** exactly as
shown; **no display fails.** Y's independent P0–P17 pass assigns the identical
statuses.

---

## 3. The bound for `E₁`

```
E₁ = ∬_{I×I}( K(τ,τ′)² − K_∞(τ,τ′)² ) W(τ,τ′) dτ dτ′.

(i)   kernel   (§2.2):  |K² − K_∞²| ≤ 2aL²|K_out| ≤ 2L²|K_out|;
(ii)  majorant (§2.3):  |W| ≤ B̄(τ)B̄(τ′),  B̄_I² ≤ 0.229ℓ²  (crude: ¼(ℓ+log4)²);
(iii) rank-one expansion + Tonelli (§5):
      ∬_{I×I}|K_out|β(τ)β(τ′) ≤ (ℓ+log4)² Σ_{k∉[0,d)}(∫_Iψ(τ−τ_k)dτ)²;
(iv)  lattice-tail sum (§2.7):  Σ ≤ 10Ψ₀² + (3/π)c_ϱΨ₀L.

(E₁-final)   |E₁| ≤ ½L²(ℓ+log4)²[ 10Ψ₀² + (3/π)c_ϱΨ₀L ]
                  ≤ (3c_ϱ/2π)·L³ℓ²Ψ₀·(1+o(1))
                  ≤ 30 · L³ ℓ² log ℓ           (q ≥ q₀),
             and with the sharp (M1):  |E₁| ≤ 0.30 c_ϱ L³ ℓ² Ψ₀.
```

The `o(1)` is `O(log 4/ℓ) + O(Ψ₀/(c_ϱL))`, both `O(1/log log q)` at worst.
*(X's §3.1 chain and Y's (E₁-1)–(E₁-4) agree; the comparator recomputed
`½·(3/π) = 3/2π`, `Ψ₀ ≤ 2 log L + 9`, `3·31.3/π ≈ 30` and confirms all of
them.)*

**The logarithms of `E₁`, named.** Exactly **one**, `Ψ₀ = ∫₀^∞ψ`, arising
twice inside §2.7: in the two exceptional terms `k = d, d+1` as `4Ψ₀²` each
(the `10Ψ₀²`, *not* dominant), and in the `j`-sum linearly together with
`1/h = L/2π` (dominant). `Ψ₀ ≤ 2 log L + 9`, `log L ≤ log ℓ = log log q + o(1)`.
**No `log T`, and no `ℓ` beyond the explicit `ℓ²`.** Exponents `α = 3`,
`β = 2`, `γ = 1`, `δ = 0`.

**Why the growing weight causes no trouble in `E₁`.** Because `E₁`'s region is
`I×I ⊂ [T,2T]²`, `B̄` is evaluated only where `log(2+|τ|/T) ≤ log 4`. **`E₁`
contains no envelope integral against a growing weight at all**; the entire
"not uniform on `ℝ²`" difficulty flagged in B.5/B.6 is confined to `E₂`. This
is the structural observation that makes correction (C2) matter: B.6's `ℝ²`
region would have moved the difficulty into `E₁` — and made `E₁` divergent.

---

## 4. The bound for `E₂`

```
E₂ = ∬_{(I×I)^c} K(τ,τ′)² W(τ,τ′) dτ dτ′.

(i)   symmetry (§2.9):  |E₂| ≤ 2∫_{τ∉I}∫_{τ′∈ℝ}K² B̄(τ)B̄(τ′);
(ii)  kernel  (§2.10):  K² ≤ aL²|K| ≤ L²Σ_{k<d}ψ(τ−τ_k)ψ(τ′−τ_k);
(iii) factorisation + Tonelli (§5):  |E₂| ≤ 2L²·F₂·∫_{τ∉I}B̄σ;
(iv)  second factor (§2.11–§2.12):
      F₂ ≤ Ψ₀(ℓ+log6) + (c_ϱ/2T)(ℓ+1+log8) = Ψ₀ℓ(1+o(1));
(v)   first factor  (§2.15–§2.17):
      ∫_{τ∉I}B̄σ ≤ (ℓ+log6)[Ψ₀ + (c_ϱL/2π)(1 + log T + log Ψ₀)]
                   + (c_ϱL/4π)(ℓ+1+log8)
                 = (c_ϱLℓ/2π)(1 + log T + log Ψ₀)(1+o(1)).

(E₂-final)   |E₂| ≤ (c_ϱ/π)·L³ℓ²Ψ₀·( 1 + log T + log Ψ₀ )·(1+o(1))
                  ≤ 20(2+ε₀)·L³ℓ²(log ℓ)²        (q ≥ q₀(ε₀)).
```

### 4.1 The logarithms of `E₂`, named and bounded

| # | factor | where produced | explicit bound |
| --- | --- | --- | --- |
| L1 | `Ψ₀` | (a) `∫_ℝψ = 2Ψ₀` in the second factor `F₂` (§2.11); (b) `ψ(Δ)` and the `min(Ψ₀,·)` branch of `h^{−1}∫_Δ^∞ψ` in `σ` (§2.15–§2.16) | `Ψ₀ ≤ 2 log L + 9 ≤ 2 log ℓ + 9 = 2 log log q + O(1)` |
| L2 | `log T` | the `Δ`-integral `∫_{c_ϱ/Ψ₀}^{2T} c_ϱ dΔ/Δ` of the `c_ϱ/Δ` branch, near region `Δ ≤ 2T` (§2.16) | `log T = (2+ε₀) log log q` **exactly** |
| L3 | `log Ψ₀` | the split point `Δ₁ = c_ϱ/Ψ₀` of that same integral (§2.16) | `log Ψ₀ ≤ log(2 log L + 9) = log log log q + O(1)` |

**and no others.** In particular:

* the two unbounded-region integrals (§2.12, §2.17) — the ones B.5 singles out
  as "the single genuinely open item in (R2)" — produce **no logarithm at
  all**: the growing weight `ℓ + log(4r/T)` against `c_ϱr^{−2}` from `2T` to
  `∞` yields `(c_ϱ/2T)(ℓ + 1 + log 8)`, an additive absolute constant beside
  `ℓ`, damped by `1/T`. **This settles B.5's open item in the affirmative**;
* there is **no `log q`-sized logarithm** anywhere;
* there is **no `√X` and no positive power of `q`** (§5.4, §5.5).

### 4.2 Where `√X` could have re-entered, and does not

**The A.4 strip factor never enters.** A.4 supplies
`|φ̂(r − iy)| ≤ e^{L|y|/2}(…) ≤ X^{1/4}(…)` for `|Im z| ≤ 1/2`, i.e. `X^{1/2}`
after squaring. **No step of Lemma 5.4's proof, before or after the
substitution, evaluates `φ̂` off the real axis.** The proof enters through
(2.20)'s *second* expression `G_{kl} = ∫_ℝ φ̂(τ−τ_k)φ̂(τ−τ_l)ν_X(τ)dτ`, in
which the arguments are real; the zero-sum expression is used only to *define*
`G` and is never re-opened. So `X^{1/2}` never multiplies anything.
*(Both solvers audited this independently: X §4.3, Y §6.4.)*

**Where `√X` does still appear, harmlessly.** In exactly one place: the
*qualitative* absolute-convergence statement licensing the interchanges (§5.1
below), where the per-character bound
`|ν_χ(τ)| ≤ (1/2π)(ℓ + log(2+|τ|/T) + 5) + (3/π)√X` is invoked. That statement
is of the form "the integral is finite", not "the integral is small"; the
value `(3/π)√X` never propagates into any size bound, because every size bound
is run on `W` after the average is taken. **This is precisely B.6's assertion,
and it is correct.**

### 4.3 The decisive transcription point

The source's printed factor `l` in `|E₂| ≪ L³B²l log L` is produced, in its
own proof, as `log T` (§2.16). In [SOURCE] `log T = l + log 2π`, so [SOURCE]
converts it silently and legitimately. In the family
`log T = (2+ε₀) log log q ≍ (2+ε₀) log ℓ`, **not** `ℓ`. Collected:

```
E₁ + E₂ ≪ c_ϱ L³ ℓ² Ψ₀ ( log T + log Ψ₀ + O(1) ) ≍ (2+ε₀) L³ ℓ² (log ℓ)²,
   [ Ψ₀ ≍ log L;  log T = (2+ε₀) log log q;  log Ψ₀ ≍ log log log q ].
```

A transcription that mechanically kept `l` (i.e. `ℓ`) would have produced
`L³ℓ³ log ℓ` — **overstating the error by `ℓ/((2+ε₀) log ℓ) ≈
log q/((2+ε₀) log log q)`**. Y calls this "the decisive point of the whole
verification"; X carries it as (S2)/§4.4; the adjudication independently
confirms it against the verbatim proof.

---

## 5. Interchange and convergence licences, collected

*(X §5.1–§5.7; Y's (J1)–(J6). The two lists agree; Y's (J6) — the explicit
statement of where Fubini is *not* available — is retained as its own item.)*

### 5.1 The per-character master majorant

For each `χ ≠ χ₀`, from `ν_χ = μ_{κ(χ)} + P_{X,χ}` (no `Π_X`), Lemma F(iv)'s
bound on `M(τ)`, and `|P_{X,χ}(τ)| ≤ (1/π)Σ_{n≤X}Λ(n)/√n ≤ (3/π)√X` (by
(5.1), `X ≥ x₀`):

```
(P)  |ν_χ(τ)| ≤ B_q + (1/2π)log(2 + |τ|/T),   B_q := (ℓ+5)/2π + 3√X/π,
```

for every `τ ∈ ℝ` — the exact family analogue of (5.4) with `Π_X` deleted.
`B_q` carries a power of `q`; **it is used only for finiteness.** The master
majorant is

```
(D)  D(τ,τ′) := ( Σ_k ψ(τ−τ_k)ψ(τ′−τ_k) )·β_q(τ)β_q(τ′),
     β_q(τ) := B_q + (1/2π)log(2 + |τ|/T),
     ∬_{ℝ²} D = Σ_k ( ∫_ℝ ψ(τ−τ_k)β_q(τ)dτ )²   (Tonelli),
```

each inner integral being finite since `ψ(r) ≤ c_ϱ/r²` and `log` grows
sublinearly. **The bi-infinite form `Σ_{k∈ℤ}` is *not* finite on `ℝ²`** — the
inner integrals are uniformly bounded only for `|τ_k| ≤ 2T` — so (D) is used
only where it is finite: with `Σ_{k<d}` (finitely many terms), or with
`Σ_{k∉[0,d)}` **restricted to a bounded `(τ,τ′)`-window**. *This is the
analytic content of correction (C2)* (§6.1): over `ℝ²` the outside-`[0,d)`
sum gives `Σ_{k∉[0,d)}(2Ψ₀B_q)² = ∞`.

### 5.2 The four interchanges

1. **Zeros ↔ integral in (5.6), per character.**
   `Σ_{k,l<d}G_{kl}² = ∬_{ℝ²}K²ν_χν_χ′`, licensed by
   `∬_{ℝ²}K²|ν_χν_χ′| ≤ L²Σ_{k<d}(∫_ℝψ(τ−τ_k)β_q(τ)dτ)² < ∞` — a *finite* sum
   of finite terms, using `|K| ≤ aL²` from (5.7) and (P). [Y: (J1).]
2. **`Σ_k` ↔ `∬` in §2.4, §2.10, §2.14.** All three are interchanges of a sum
   of nonnegative terms with an integral of a nonnegative integrand: §2.4 is
   **Tonelli** (finite by §2.7 *a posteriori*, which also confirms that the
   signed integral `∬_{I×I}K_out(K+K_∞)W` converges absolutely); §2.10 is
   Tonelli with the finite `Σ_{k<d}`; §2.14 is a finite sum, so linearity
   suffices. [Y: (J4), (J5).]
3. **`avg_χ` ↔ the double integrals, and ↔ the `E₁/E₂` splitting.**
   `avg_χ` is a **finite** average, and each per-character integral is
   absolutely convergent by item 1, so finite linearity gives
   `avg_χ ∬K²ν_χν_χ′ = ∬K²W` — on `ℝ²` and on each of the three
   sub-regions/sub-kernels. **B.6's assertion that "the average commutes with
   the integrals and with the `E₁/E₂` splitting" is verified**, with the
   caveat that it commutes with *[SOURCE]'s* splitting (`I×I` and `(I×I)^c`),
   not with B.6's own `ℝ²` splitting, whose individual pieces are infinite.
   Note the resulting bound is a bound on the *family average* only:
   individual characters may (and generically do) have end effects of size
   `≍ L³X`, a power of `q`. [Y: (J2), (J3).]
4. **Cauchy–Schwarz over the family, inserted under the integral sign.**
   `|W(τ,τ′)| ≤ (avg_χ ν_χ(τ)²)^{1/2}(avg_χ ν_χ(τ′)²)^{1/2} = B̄(τ)B̄(τ′)` is
   a **pointwise** inequality between measurable functions (Cauchy–Schwarz in
   `L²` of the finite probability space `{χ ≠ χ₀}`), hence may be inserted
   inside any integral with nonnegative kernel. Measurability: `ν_χ` is
   real-analytic (B.1(a)), so `W` is continuous and `B̄` is a finite root of a
   finite sum of squares of continuous functions.

### 5.3 Where Fubini is *not* available — Y's (J6)

`∬_{ℝ²}K_∞²|W| = +∞` (proof in §6.1). Consequently **no decomposition may
subtract `∬_{ℝ²}K_∞²W` as a standalone object.** B.6's `E₁`-display does
exactly that and is therefore formally divergent. [SOURCE]'s proof never forms
it — its `K_∞²` insertion happens only on `I×I` — so Lemma 5.4's actual
argument is unaffected. *(The adjudication singles this out as "a genuinely
good touch: it localises exactly why B.6's ℝ² display is void while
[SOURCE]'s order of operations is safe.")*

### 5.4 Region splittings and standing hypotheses

Four region splittings are used, each a decomposition into disjoint measurable
pieces of a domain on which the integrand is absolutely integrable (so only
countable additivity is needed): `ℝ² = (I×I) ⊔ (I×I)^c`;
`(I×I)^c ⊆ ({τ∉I}×ℝ) ∪ (ℝ×{τ′∉I})` (a *union*, used as an inequality with the
factor 2 from symmetry); `{|τ′−τ_k| ≤ 2T} ⊔ {|τ′−τ_k| > 2T}`;
`{τ∉I, Δ ≤ 2T} ⊔ {τ∉I, Δ > 2T}`, and inside it the `Δ`-split at `Δ₁ = c_ϱ/Ψ₀`
realising `min(Ψ₀, c_ϱ/Δ)`.

Standing hypotheses: `q` prime, `q ≥ q₀(ε₀)` with `q₀` large enough that
(a) `2 ≤ X < q/2` (B.4 — genuinely `ε₀`-dependent), (b) `ℓ ≥ 51` (for (M)),
(c) `L ≥ 8` (so `w = 1` is admissible in (2.11)), (d) `X ≥ x₀` (for (5.1)).
**No other hypothesis is used.**

---

## 6. Region, window and the corrections to B.6

### 6.1 (C2) `E₁`'s region: B.6's `ℝ²` display is `∞ − ∞`

B.6 writes `E₁ := ∬_{ℝ²}(K_d² − K_∞²)ν(τ)ν(τ′)dτdτ′`. **Run on `W`, this is
ill-defined:**

* `∬_{ℝ²}K_d²|W| ≤ aL²Σ_{k<d}(∫_ℝψ(τ−τ_k)B̄(τ)dτ)² < ∞` — finitely many `k`,
  each factor finite (§5.1). So `∬_{ℝ²}K_d²W` is finite.
* `∬_{ℝ²}K_∞²W = L²∬_{ℝ²}Φ(τ−τ′)²W = +∞`. The archimedean part of `W` is
  bounded below on the diagonal and grows:
  `W_arch ≍ (1/2π)²log²(q|τ|/2π) → ∞` as `|τ| → ∞` (Lemma F(iv) / B.3 Step 6,
  `Re ψ` increasing in `|τ|`, `μ_κ > 0` for `|τ| ≥ 1`), while
  `∫_ℝΦ(x)²dx = 2πbL > 0`; so the inner integral `∫_ℝ W(τ,τ−x)dτ` diverges for
  every `x`. *(Y makes the same computation quantitatively: near the diagonal
  `Φ(x) ≥ aL/2` for `|x| ≤ 1/L` via the continuity bound `|Φ′| ≤ aL²/2`; and
  with `τ* = e^{10L}/q`, `W ≥ 1` on the strip
  `{τ ≥ τ*, |τ−τ′| ≤ 1/L}`, giving `∬ K_∞²W ≥ L²(aL/2)²(1/L)∫_{τ*}^∞dτ = ∞`.
  The comparator recomputed both forms.)*

Hence `E₁`'s region **must** be a bounded window. [SOURCE]'s `I×I` works;
`ℝ²` does not. This is a bookkeeping error in B.6, not a fatal one, since
[SOURCE]'s split is available and gives the claimed bound. B.6's "kernel
corrected" parenthesis fixes a different (real) error and does not address
this one.

### 6.2 (C-c) B.6's lattice-tail claim is geometrically false — Y (Fable)'s catch

*This finding is Y's alone; X never states it. The adjudication verifies it
and lists it among Y's distinctive contributions.*

B.6's "resulting accounting" asserts that the lattice-tail piece is
`≪ B̄²L·(envelope mass beyond the lattice) ≪ ℓ²L(qT)^{−K′}`, reading the
outside-lattice envelope mass as a **Gevrey tail at distance ≥ the window
length**. That reading is geometrically wrong:

> the nearest omitted lattice points `τ_{−1}, τ_{d+1}` sit at distance
> `h = 2π/L` from `I`, **not** at the window length; the envelope mass there
> is `≍ Ψ₀`, not exponentially small.

The true size of the lattice-tail contribution is the `≍ L³ℓ²Ψ₀` of
(E₁-final) — *larger* than B.6's intermediate claim, but *smaller* than its
collected claim `L³ℓ²·(log-factors)`. **So (T1) survives while B.6's
intermediate accounting does not**, and the `(qT)^{−K′}` factor must be
deleted from B.6's supporting text.

*(A `(qT)^{−K′}`-type factor is not fictitious in general — it is exactly what
the Gevrey branch gives for a truncation at distance `D₀` outside `I′`, §6.3.
The error is that B.6 applies it at the lattice scale `h`, where it does not
hold.)*

### 6.3 `I` versus `I′`: `E₂` improves, `E₁` degrades (C3)

**`E₂` under `I′ = (T−D₀, 2T+D₀]` only improves.** For `τ ∉ I′` the distance
to the lattice `{τ_k}_{k<d} ⊂ (T,2T]` is `≥ Δ′ + D₀`, `Δ′ := dist(τ,I′)`, so
§2.15 gives `σ(τ) ≤ ψ(Δ′+D₀) + (L/2π)min(Ψ₀, c_ϱ/(Δ′+D₀))` and §2.16 becomes

```
∫_0^{2T}(L/2π) c_ϱ/(Δ′+D₀) dΔ′ = (c_ϱL/2π) log((2T+D₀)/D₀)
   = (c_ϱL/2π)( log T − 2 log ℓ + O(1) ) = (c_ϱL/2π)( ε₀ log log q + O(1) ).
```

So **L2 improves from `(2+ε₀) log log q` to `ε₀ log log q + O(1)`**, and L3
disappears entirely (since `D₀ ≍ ℓ² ≫ c_ϱ/Ψ₀`). The remaining term `ψ(Δ′+D₀)`
is governed by the Gevrey branch:
`e^{−(2/3)√D₀} = e^{−(λ/4)(1+ε₀/4)ℓ} = (qT/2π)^{−(λ/4)(1+ε₀/4)}` — **the one
place in the entire verification where the stretched-exponential branch is
used**, and it is used for a term that was already negligible. The final
bound is therefore stated with `I`, the conservative choice. *(Y reaches the
same conclusion for `E₂` by its own route, §6.3, and adds the superpolynomial
saving `∫_{D₀}^∞ψ = q^{−c(ε₀)+o(1)}`.)*

**`E₁` under `I′` genuinely degrades — adjudicated in X (Opus)'s favour.**
Y's §6.3 claims "every step goes through … no step changes; only implied
constants and `o(1)`'s", on the grounds that the lattice sits inside `I′` so
distances only improve. That is true for the `k ∈ [0,d)` distances (the `E₂`
side) and **false for `E₁`**:

> If the decomposition is performed on `I′×I′` while the lattice is kept at
> `{τ_k}_{0≤k<d} ⊂ (T,2T]`, the *omitted* points `τ_{−1}, τ_{−2}, …` and
> `τ_d, τ_{d+1}, …` with `jh < D₀` lie **inside** the integration window, at
> distance zero from it. Their `∫_{I′}ψ(τ−τ_k)dτ` is not small — it is
> `≍ 2Ψ₀` each — and there are `2⌈D₀/h⌉ = 2⌈D₀L/2π⌉ ≍ ℓ³` of them. Hence
>
> ```
> Σ_{k∉[0,d)}( ∫_{I′}ψ(τ−τ_k)dτ )² ≳ c·(D₀L)Ψ₀² ≍ ℓ³(log ℓ)²,
> ```
>
> against the `I`-version's `(3/π)c_ϱΨ₀L ≍ ℓ log ℓ` — a degradation by
> `≍ D₀Ψ₀ ≍ ℓ² log ℓ`, giving `|E₁| ≍ L³ℓ⁴(log ℓ)²`, i.e. **two full powers
> of `ℓ = log q` above (T1)**.

*Adjudication (COMPARISON §3.2): "X is right. Pure lattice geometry, checked
above… Y's blanket claim is false for `E₁` (harmless for `E₂`, where Y's
reasoning is correct)."* Two mitigations are on the record: Y's own §1.5/§6.2
pins `E₁` to `I×I` on independent (divergence) grounds, so Y's derivation is
not affected by its own §6.3 slip; and under the matched-scale ratio (§7) even
the degraded bound remains `o(1)`.

**The fix is forced, and is the one [SOURCE] already makes:** `E₁`'s window
must match the lattice span, i.e. `I×I` with `τ_k ∈ I` for `0 ≤ k < d`. (If
`I′×I′` is wanted, the lattice must be extended to `d′ := ⌊(T+2D₀)/h⌋`, after
which `E₁` is again `≪ L³ℓ²Ψ₀`.) B.6 specifies neither, since it writes `ℝ²`
— so its import specification does not pin this down, and the naive reading
`I′×I′` (suggested by "`E₂` := the `I′`-truncation error") is the wrong one.
**This is a real gap in B.6's import specification**, repairable but not
repaired there.

### 6.4 The two counterfactuals — including the shared slip, corrected

*Both solutions understated the first counterfactual by a factor `L`. The
adjudication caught it in both (COMPARISON §1(c).1 and §2(c).2: "a shared,
direction-safe slip"). The corrected figures are stated here.*

**(a) If B.6(a)'s literal envelope `ψ_B` is used** (no `min` with (2.17)):
`Ψ₀ ≍ L`. Both solutions then reused the formula `min(Ψ₀, c/(jh))` with
`Ψ₀ ≍ L` and obtained `Σ ≍ L²`, hence `|E₁| ≍ L⁴ℓ²`. **That is wrong.** The
`c/Δ` branch of that formula is invalid for the literal envelope at `Δ < 1`:
there `∫_Δ^∞ψ_B ≈ L(1−Δ)`, not `c/Δ`. **The true damage is**

```
Σ_{k∉[0,d)}( ∫_I ψ_B(τ−τ_k)dτ )² ≍ L³,        |E₁| ≍ L⁵ ℓ².
```

The direction is unchanged and the conclusion — **(C1) is not cosmetic** —
holds *a fortiori*; only the printed size was wrong, in both solutions.

**(b) If `E₁` is taken over `I′×I′` with the lattice unchanged** (§6.3):
`|E₁| ≍ L³ℓ⁴(log ℓ)²`, breaking the accounting by two powers of `ℓ`. So (C3)
is not cosmetic either.

---

## 7. Scales: the main term, and the true ratio

*This section follows Y (Fable)'s diagnosis (C-d), which the adjudication
ruled correct against X's (COMPARISON §3.1 and Task 2.2), and X's explicit
computation of the archimedean main term, which the adjudication confirms.*

### 7.1 The scale on which `E₁`, `E₂` live

By (5.6), `L² tr G̃² = ∬K²νν′`; averaging, `L² avg_χ tr G̃_χ² = ∬K²W`. So the
`E₁`, `E₂` produced by the decomposition (§2.1) live at the **`L² tr G̃²`
(`∬`) scale**, and the main term at that scale is `∬_{I×I}K_∞²W = L²M̄`.
Equivalently, at the `tr G̃²` (trace) scale the error is `(|E₁|+|E₂|)/L²` and
the main term is `M̄`.

### 7.2 The main term at each scale

From Prop. 5.5's method with `W_arch = (ℓ²/4π²)(1 + O(1/ℓ))` on `I×I` (B.3
Step 6: `μ_κ(τ) = (1/2π)log(q|τ|/2π) + O(τ^{−2}) > 0` for `|τ| ≥ 1`; `μ_κ`
takes only two values as `χ` varies, so `W_arch = p_eμ_0μ_0′ + p_oμ_1μ_1′`,
`p_e + p_o = 1`) and, by (2.15)/(2.18) and §5.4 of [SOURCE]
(`∫_ℝΦ² = 2πbL`, `∫_ℝΦ(x)²|x|dx ≪ log L`),

```
∬_{I×I}Φ(τ−τ′)²dτdτ′ = ∫_ℝ(T − |x|)_+Φ(x)²dx = 2πbLT + O(log L),
∬_{I×I}Φ²W_arch = ( bLTℓ²/2π )( 1 + O(1/ℓ) ) + O(ℓ² log L),
⇒   L² M̄ = (b/2π) L³ T ℓ² (1 + o(1))  ≍  L⁴ T ℓ        (archimedean part).
```

*(Y proves the archimedean part two-sidedly:
`ℓ²/4π²(1−o(1)) ≤ W_μ ≤ (ℓ+log2)²/4π²(1+o(1))` on `I×I` and
`∬_{I×I}Φ² = 2πbLT(1−o(1))`, giving `M̄_μ = Θ(bLTℓ²/2π)`; and bounds the
remainder `|M̄ − M̄_μ| ≪ LTℓ²` by Cauchy–Schwarz over the family with
Lemma F(iii). The prime/cross parts satisfy `|R| ≪ L²Tℓ`; the
**no-cancellation lower bound** is §5.4/(R1) material outside this item —
see §8.3(iii) and §9.)*

### 7.3 (T2) is true at the trace scale; (T3) divides across scales

The two solutions certified **identical numbers** and differed only in
diagnosis. X (Opus) declared "(T2) as stated is wrong … understates by
`≍ Lℓ ≍ (log q)²`" and guessed that "(T2) has confused `M` with `∫_I ν`".
X's *number* is right — the correct normaliser for `E₁+E₂` as defined is
`L²M̄ ≍ L³Tℓ²` — but the mechanism is not. **The adjudication rules for Y:**

> Since `L = λℓ` with `λ = 1 − 1/log log q → 1`, we have `LTℓ² ≍ L²Tℓ`.
> Therefore **(T2)'s asserted `≍ L²Tℓ` is a literally true statement about
> `M̄`** — the main term at the `tr G̃²` (trace) scale. The defect is not in
> (T2) at all: it is that **(T3) divides the `∬`-scale error `L³ℓ²·logs` by
> the trace-scale main term `L²Tℓ`** — mixing scales by exactly a factor
> `L²`, and thereby *overstating* the ratio by `L²`.

*(COMPARISON §3.1: "Y is right… The numbers X and Y certify are identical;
only the diagnosis differs, and Y's mechanism (scale mixing) is the correct
one. Confirmed post hoc by the article's own text: B.6 defines the E's on the
`∬` scale and quotes the main term at the trace scale."* X flagged its own
uncertainty here with an explicit 45% sub-confidence — see §9.1.)

**Consequently, X's §6.1 "(T2) is misstated" is withdrawn from this document**
and replaced by the scale statement above; X's *value* for the `∬`-scale
normaliser, `L²M̄ ≍ L³Tℓ²`, is retained, since it is the same statement read
on the other scale.

### 7.4 The true ratio

```
(E₁+E₂)/(L²M̄) ≍ [ c_ϱ L³ℓ²Ψ₀ log T ] / [ (b/2π) L³Tℓ² ]
              =  (2πc_ϱ/b)·Ψ₀·log T / T
              ≍  (2+ε₀)(log L)(log log q)/T
              =  O( (2+ε₀)(log log q)²(log q)^{−(2+ε₀)} )  =  o(1),
```

for every fixed `ε₀ > 0` — indeed **with two full powers of `log q` to
spare**; it would tolerate `ε₀ = 0`. (The strict need for `ε₀ > 0` in the
programme comes from `D₀/T = O(ℓ^{−ε₀})` and B.4's `X < q/2` margin, not from
this step.) Note that **`ℓ²` cancels between error and main term**: the true
relative error is purely logarithmic over `T`.

In the language of the brief's requirement 1.1.3: the ratio is of the form
`ℓ²(log ℓ)^c/T` with **`c = 2` exactly** — *not* of the form `ℓ^{2+δ}/T` with
`δ > 0`, which would fail for `ε₀ ≤ δ`. The exponent of `ℓ` is exactly
`β = 2`; the only excess over `ℓ²/T` is `(log ℓ)² = (log log q)² =
(log q)^{o(1)}`. **No positive power of `log q` survives.**

### 7.5 Verdict on the two printed accountings

The article (v1.9) carried two accountings of the end effects:

* **Accounting A** (B.6, repeated in §6 (R2)): `E₁+E₂ ≪ L³ℓ²·(log-factors)`
  against a main term `≍ L²Tℓ`; ratio `≍ Lℓ/T ≍ ℓ²/T = (log q)^{−ε₀}`.
* **Accounting B** (§7 (G1)): quotes the source's printed
  `|E₁| ≪ L³B² log L`, `|E₂| ≪ L²Ψ₀B·BLl ≪ L³B²l log L`, substitutes
  `B² → ℓ²`, concludes ratio `ℓ log ℓ/T ≍ (log q)^{−1−ε₀} log log q`.

**Neither is right as printed; each is right about the half the other got
wrong.**

| | error bound | main-term normaliser | printed ratio | status |
| --- | --- | --- | --- | --- |
| B.6 (A) | `L³ℓ²·logs` — **correct** (`logs = (log L)(log T)`) | `L²Tℓ` — **wrong scale** (should be `L²M̄ ≍ L³Tℓ²`) | `Lℓ/T ≍ (log q)^{−ε₀}` | overestimate by `L²`; still `o(1)` |
| (G1) (B) | `L³ℓ³ log L` — **overstated by `ℓ/log T`** (the source's `l` is `log T` in disguise) | matched `∬`-scale — **correct** | `ℓ log ℓ/T ≍ (log q)^{−1−ε₀} log log q` | overestimate by `ℓ/((2+ε₀) log ℓ)`; still `o(1)` |
| **true** | `≍ (2+ε₀)L³ℓ²(log ℓ)²` | `L²M̄ = (b/2π)L³Tℓ²` | `≍ (2+ε₀)(log log q)²(log q)^{−(2+ε₀)}` | `o(1)` for every `ε₀ ≥ 0` |

The dangerous cross-reading (G1's error over B.6's main term, ratio
`(log q)^{1−ε₀} log log q`, fatal for `ε₀ ≤ 1`) **evaporates once the error is
corrected**: even the scale-mixed comparison with the true error gives
`ℓ²(log ℓ)²/T = (log q)^{−ε₀}(log log q)² = o(1)` for every `ε₀ > 0`.

---

## 8. THE FINAL STATEMENT

### 8.1 What is now proved

> **Theorem (Lemma 5.4, family form — the majorant matching).**
> Let `q` be prime, `ε₀ > 0` fixed, `T = (log q)^{2+ε₀}`,
> `ℓ = log(qT/2π)`, `λ = 1 − 1/log log q`, `L = λℓ`, `X = e^L`, `I = (T,2T]`,
> `h = 2π/L`, `τ_k = T + kh`, `d = ⌊LT/2π⌋`, and let `φ` be [ARTICLE]'s
> Gevrey window `φ(u) = ϱ_B((L/2 − |u|)/w)` with `w = 1`. Let
>
> ```
> W(τ,τ′) := avg_χ[ν_χ(τ)ν_χ(τ′)],   B̄(τ)² := avg_χ ν_χ(τ)²,
> E₁ := ∬_{I×I}(K² − K_∞²)W,          E₂ := ∬_{(I×I)^c}K² W.
> ```
>
> Then for all `q ≥ q₀(ε₀)`, with `c_ϱ = 4‖ϱ_B′‖_∞ + 4‖ϱ_B″‖₁ ≤ 31.3`,
> `Ψ₀ = 4 + 2 log(c_ϱL/4) ≤ 2 log L + 9`, `B̄_I² := sup_{τ∈I} B̄(τ)² ≤ 0.229 ℓ²`,
> and `log T = (2+ε₀) log log q`:
>
> ```
>   |E₁| ≪ L³ B̄_I² Ψ₀              ,        |E₂| ≪ L³ B̄_I² Ψ₀ log T ,
>
>   |E₁| + |E₂| ≤ (c_ϱ/π)·L³ℓ²·Ψ₀·( 5/2 + log T + log Ψ₀ )·(1 + o(1))
>               ≤ 20(2+ε₀)· L^{3} ℓ^{2} (log L)^{1} (log ℓ)^{1}
>                 i.e.  α = 3, β = 2, γ = 1, δ = 1, C = 20(2+ε₀),
> ```
>
> and, on the matched `∬`-scale of (5.6), against the main term
> `∬_{I×I}K_∞²W = L²M̄ = (b/2π)L³Tℓ²(1+o(1))`:
>
> ```
>   (|E₁| + |E₂|) / (L² M̄)  ≍  (2+ε₀)(log log q)² (log q)^{−(2+ε₀)}  =  o(1)
>                                            for every fixed ε₀ > 0.
> ```
>
> Equivalently, dividing by `L²`:
> `avg_χ tr G̃_χ² = M̄ + O( c_ϱ L ℓ² (log L)(1 + log T) )`.
> No `√X`, no `X`, and no positive power of `q` or of `log q` occurs in any
> size bound; the surviving power is `(log q)^{−(2+ε₀)}`, with two full powers
> of `log q` to spare.

### 8.2 Every logarithm, named

The placeholder "(log-factors)" is eliminated. The complete list is
`Ψ₀·(5/2 + log T + log Ψ₀)` — three factors and no others:

| factor | produced by | order |
| --- | --- | --- |
| `Ψ₀ = 4 + 2 log(c_ϱL/4)` (envelope mass, (2.18)) | `E₁`: the `j`-sum split at `j₀ = c_ϱ/(hΨ₀)` and the exceptional terms `k = d, d+1` (§2.7). `E₂`: `∫_ℝψ = 2Ψ₀` in the second factor (§2.11) and the `min(Ψ₀,·)` branch of `h^{−1}∫_Δ^∞ψ` in `σ` (§2.15–§2.16) | `≤ 2 log L + 9 = 2 log log q + O(1)` |
| `log T` | `E₂` only: the `Δ`-integral `∫_{c_ϱ/Ψ₀}^{2T} c_ϱ dΔ/Δ` of the `c_ϱ/Δ` branch over the near region `Δ ≤ 2T` (§2.16) | `= (2+ε₀) log log q` **exactly** |
| `log Ψ₀` | `E₂` only: the split point `Δ₁ = c_ϱ/Ψ₀` of that same integral (§2.16) | `≤ log log log q + O(1)` |

`E₁` carries **only** `Ψ₀`, entering linearly (B.6's "quadratically in `E₁`"
is wrong; (G1)'s `log L` is right). The two unbounded-range integrals (§2.12,
§2.17) produce **no logarithm at all**.

### 8.3 The three conditions of the closure, and how each is met

All three were identified identically by both solvers and are all repairable.

**(i) The envelope must be (2.17)'s (or its Gevrey intersection), not
B.6(a)'s literal one.** *Met* by taking
`ψ = min{L, 2/|r|, c_ϱ/(wr²), C_ϱ(1+w|r|)|r|^{−1}e^{−(2/3)√(w|r|)}}` (§1.2).
This is legitimate at no cost, because [ARTICLE]'s profile `ϱ_B` is an
admissible [SOURCE] profile (`C^∞`, nondecreasing, `0` on `(−∞,0]`, `1` on
`[1,∞)`), so (2.13)/(2.14)/(2.16)/(2.17)/(2.18) apply verbatim, with
`c_ϱ ≤ 31.3` computed from the brief's own `ϱ_B` and `I_b`, and the `2/|r|`
branch free from `‖φ′‖₁ = 2`. The counterfactual (§6.4(a)) shows the literal
envelope would cost a factor `L/log L` and break the accounting.

**(ii) `E₁` must be taken on a window matching the lattice span.** *Met* by
using [SOURCE]'s own split — `E₁` over `I×I`, `E₂` over `(I×I)^c` — with
`τ_k ∈ I` for `0 ≤ k < d`. B.6's `ℝ²` display is `∞ − ∞` (§6.1) and the naive
`I′×I′` reading degrades `|E₁|` to `≍ L³ℓ⁴(log ℓ)²` (§6.3). The alternative
repair, if `I′×I′` is wanted, is to extend the lattice to
`d′ = ⌊(T+2D₀)/h⌋`. `E₂` is unaffected — under `I′` it strictly improves
(`log T ⟶ ε₀ log log q + O(1)`, `log Ψ₀` disappears).

**(iii) The main-term *lower* bound — that the prime part does not cancel the
archimedean part of `M̄` — remains (R1)/§5.4 content, outside this item.**
*Met in the sense the article already frames it, and not otherwise.* What is
proved here: the archimedean part `M̄_μ = Θ(bLTℓ²/2π)` two-sidedly, and
`|M̄ − M̄_μ| ≪ LTℓ²` (Cauchy–Schwarz over the family + Lemma F(iii)). What is
*not* proved here: that `2M̄[μ,P] + M̄[P,P]` does not cancel `M̄_μ` from below.
The family Cauchy–Schwarz bounds are of the same order as `M̄_μ`
(`0.32ℓL + 0.11L² ≈ 0.43ℓ²` against the archimedean lower bound
`ℓ²/4π² ≈ 0.025ℓ²`), so they *cannot* exclude cancellation — a gap quantified,
not waved at. **Lemma 5.4's own statement — `avg_χ tr G̃² = M̄ + O(error)` —
does not need it.** See §9.2.

### 8.4 What B.6 and (G1) should say

**B.6.** On the `∬`-scale throughout:
`E₁+E₂ ≪ c_ϱL³ℓ²(log L)(log T) ≍ (2+ε₀)L³ℓ²(log log q)²` against the main
term `∬_{I×I}K_∞²W = L²M̄ ≍ (b/2π)L³Tℓ²`; ratio
`≍ (2+ε₀)(log log q)²(log q)^{−(2+ε₀)} = o(1)` for every `ε₀ > 0`. Four
repairs to its supporting text: (i) `E₁`'s region is `I×I` (the `ℝ²` display
is `∞ − ∞`); (ii) the envelope must intersect (2.17)'s `2/|r|` and `c_ϱ/r²`
branches; (iii) the lattice-tail piece is `≍ L³ℓ²Ψ₀`, **not**
`ℓ²L(qT)^{−K′}` — the nearest omitted lattice points sit at distance
`h = 2π/L`, not at the window length; (iv) `Ψ₀` enters `E₁` linearly, not
quadratically.

**(G1).** That the matching has been carried out; that the source's printed
`l`-factor in `|E₂| ≪ L³B²l log L` is `log T` in origin and transcribes to
`(2+ε₀) log log q`, not `ℓ`, in the family; the re-derived bounds
`|E₁| ≪ L³B̄_I²Ψ₀`, `|E₂| ≪ L³B̄_I²Ψ₀ log T` with `B̄_I² ≤ 0.229ℓ²`; and the
matched-scale ratio above. **(G1)'s own inference — "the worst conceivable
loss is a power of `log log q`" — is thereby confirmed** (the certified loss
is `(2+ε₀)(log log q)²`), and its ratio `ℓ log ℓ/T` should be replaced by the
smaller true one. This supersedes both printed ratios, resolves the external
review's §C-1 (one scale, one error bound, one ratio), and shrinks the missing
budget entry M-1 to `O((log log q)²(log q)^{−(2+ε₀)})`, comfortably inside the
display's `O((log q)^{−1−ε₀})` term.

---

## 9. Honesty

### 9.1 The split confidences, preserved

Both solutions self-assessed under the brief's ground rule 6; both are
recorded here unmodified, because their *structure* is part of the evidence.

**X (Opus): 72% overall**, on a defined scale — "my probability that a careful
referee, given the same two documents in full, would agree with the verdict
`CLOSES` *and* with the final display's exponents `α=3, β=2, γ=1, δ=1` and
with the identification of the three named logarithms" — **split** into:

* **≈ 92%** on the weaker claim that the substitution `B² ⟶ B̄(τ)B̄(τ′)` does
  not break Lemma 5.4, i.e. that the answer to B.5's "single genuinely open
  item" is yes;
* **≈ 45%** that (T2) is genuinely misstated rather than referring to a
  normalisation the brief does not display.

*The adjudication singles this out: "the split tracks exactly where the
argument is soft." It was right to: the 45% branch is precisely the one that
was subsequently adjudicated against X (§7.3) — (T2) was indeed referring to
another normalisation, namely the trace scale. The 92% branch, which is the
verdict-bearing claim, stands and was confirmed by independent recomputation.*
X names what would move it: sight of the family analogue of [SOURCE]
§5.4–§5.5 would settle §7.2 and move confidence to ≈ 88%.

**Y (Fable): 80%** that the derivation is correct as stated, including its
four corrections and the verdict, naming what would move it most: sight of
[SOURCE]'s actual §5.4–§5.6 evaluation of `M[P,P]` and `M[μ,P]`, and a
numerical value for `c_B` (which X in fact computed: `c_ϱ ≤ 31.3`; the
adjudication rules Y's hedge "safe but unnecessary").

**Consolidated position.** The verdict `CLOSES` and the final display of §8.1
are supported by: two independent derivations reaching the identical bound by
different routes with consistent constants; a blind comparator's independent
recomputation of every load-bearing step (the lattice-tail sum, both
growing-weight envelope integrals, the `E₂` `Δ`-integral, the archimedean main
term, the final ratio) *before* reading either solution's conclusions; and the
resolution of all four points of disagreement from the source material. The
`45%` branch of X's confidence is now discharged, in Y's favour.

### 9.2 The weakest steps, consolidated

Drawn from both solutions' own "three weakest steps" and from the
adjudication's error findings. **This is the honest list of where the
certificate is thinnest.**

1. **The main term's *lower* bound (X#1, Y#3, §8.3(iii)).** Only the
   *archimedean* part of `M̄` is established here. The cross term
   `2M̄[μ_κ, P_{X,χ}]` and prime term `M̄[P_{X,χ},P_{X,χ}]`, averaged over `χ`,
   are assumed not to cancel it; they are not sign-definite off the diagonal,
   and the available family Cauchy–Schwarz bounds are of the same order as the
   quantity they would have to be smaller than. Settling it requires the
   family analogue of [SOURCE] §5.4–§5.6 (not quoted in the brief) and, in the
   family setting, exactly the `mn ≡ ±1` classes that B.5 assigns to (R1).
   **Lemma 5.4's own statement does not depend on it**, and both solutions
   verified the ratio in a reading that does not require it.
2. **The transfer of (2.13)/(2.17)/(2.18) to [ARTICLE]'s Gevrey window
   (X#2, Y#1).** Argued from "`ϱ_B` is `C^∞`, nondecreasing, `0` on `(−∞,0]`,
   `1` on `[1,∞)`, hence a legal `ϱ`", with `‖ϱ_B″‖₁ = 2‖ϱ_B′‖_∞` from the
   unimodality of `ϱ_B′`. Neither solver saw [ARTICLE]'s actual definition of
   `φ` in terms of `ϱ_B` (the brief says "Gevrey flat-top with the
   integral-of-bump ramp" without displaying the (2.12)-analogue). If
   [ARTICLE] normalises the ramp differently — e.g. ramp width proportional to
   `L`, which (2.11) permits — then `Ψ₀ = 4 + 2 log(c_ϱL/4w)` changes (with
   `w ≍ L` it becomes `O(1)`, *better*), but the `c_ϱ/(wΔ)` bounds in §2.16
   change by `1/w` and **have not been re-audited** under that normalisation.
   The comparator verified the norms themselves.
3. **The `I′` degradation (C3) is method-relative, not a lower bound on `E₁`
   (X#3).** *This distinction was praised by the adjudication as one "most
   solvers would not volunteer", and it is preserved verbatim in substance:*
   the estimate `∫_{I′}ψ(τ−τ_k)dτ ≍ 2Ψ₀` for the `≍ D₀/h` lattice points
   inside the window is right for the **majorant**, but is not a lower bound
   for `|E₁|` itself — `K_out` could conceivably enjoy cancellation there that
   the envelope destroys. So (C3) is rigorous as a statement that *this method*
   fails on `I′×I′`, **not** as a statement that `E₁` is genuinely that large.
4. **The divergence of `∬_{ℝ²}K_∞²W` (Y#2, §6.1).** It relies on `W_μ`
   dominating the family-uniform `|2W_{μP} + W_P| ≪ ℓL + L²` bound only from
   `τ ≥ e^{10L}/q` onwards, and on the `Φ′`-continuity estimate near the
   diagonal. A subtlety in the sign or size of `W` at such extreme heights
   could soften "divergent" to merely "not absolutely convergent" — **but
   correction (C2)/(C-a), that the `I×I` reading is the only licensed one,
   stands either way.**
5. **The shared slip (§6.4(a)).** Both solutions understated the literal-
   envelope counterfactual by a factor `L` (`Σ ≍ L²`, `|E₁| ≍ L⁴ℓ²`; true
   `Σ ≍ L³`, `|E₁| ≍ L⁵ℓ²`), by reusing the `min(Ψ₀, c/(jh))` formula outside
   its range of validity. Direction-safe, and corrected here — but it is the
   one place where **two independent derivations made the same mistake**, and
   is therefore evidence about the limits of the agreement (§9.3).

### 9.3 What remains internal-verification-only

* **No external referee has seen this.** The verdict rests on two model-
  generated derivations plus one model-generated blind adjudication. The
  adjudication is genuinely independent in the sense that it recomputed the
  load-bearing steps from the brief before reading either solution's
  conclusions — but it is not an external mathematical referee.
* **Everything is derived from the frozen brief's verbatim extracts.** Neither
  solver, nor the comparator, saw [SOURCE] itself. A defect in what the brief
  extracted (a mis-transcribed display, an omitted hypothesis) would be
  invisible to all three, since all three read the same brief. §9.2(5) is the
  demonstrated instance of a shared blind spot inside the shared material.
* **[SOURCE] §5.4–§5.6 was never sighted.** Both solvers name this as the
  single thing that would most move their confidence.
* **§8.3(iii) — the no-cancellation lower bound for `M̄` — is imported, not
  proved.** It remains (R1)/§5.4 content, exactly as the article frames it.
* **Numerical constants** (`c_ϱ ≤ 31.3`, `B̄_I² ≤ 0.229ℓ²`, `Ψ₀ ≤ 2 log L + 9`,
  `C = 20(2+ε₀)`) were computed by X and re-derived by the comparator, but
  have not been machine-checked.

---

## 10. For the methodology section

*(Ready to splice into the article's methodology narrative. No tex file was
edited in producing this document.)*

> The closure of (G1) was produced under a pre-registered blind protocol
> rather than by a single derivation. A task brief was frozen and committed
> before any run (commit `14e8091`, 854 lines): it reproduced verbatim every
> extract of the two sources needed for the matching, fixed the notation
> collisions between them, declared the source gaps, and stated non-negotiable
> requirements — line-by-line treatment of every displayed inequality, every
> logarithm named and bounded, every interchange licensed with its majorant
> exhibited, and a final inequality with written exponents. Two solvers of
> different models then ran that identical brief independently and sealed
> (Opus, 15 August, 1150 lines; Fable, 17 August, 847 lines), with no
> mathematical content — not even the verdict — returned to the coordinator
> before both had finished; a third agent then graded them blind, as `X` and
> `Y` with no model labels, having first recomputed the load-bearing steps
> from the brief itself, and the model identities were revealed only after the
> grading was fixed. Both solvers returned `CLOSES` and, by visibly different
> routes and presentations, derived the *same* error bound with consistent
> constants —
> `|E₁|+|E₂| ≪ c_ϱ L³ℓ²Ψ₀(log T + log Ψ₀ + O(1)) ≍ (2+ε₀)L³ℓ²(log log q)²` —
> agreeing on every exponent, on all three named logarithms, on the two
> structural corrections to B.6 (the region for `E₁`, the envelope), and on
> the decisive transcription point that the source's printed factor `l` is
> `log T` in origin and is therefore `(2+ε₀) log log q`, not `log q`, in the
> family. The strengths proved complementary rather than redundant: the Opus
> solution was the more complete certificate (explicit constants, including
> `c_ϱ ≤ 31.3` computed from the article's own profile, and full coverage of
> the brief's checklist, including a lattice-window mismatch the other missed),
> while the Fable solution was the sharper diagnostician (the scale analysis
> that resolved the article's two conflicting accountings, and a geometrically
> false lattice-tail claim in B.6 that the other never stated) — and each
> caught something the other did not, so the consolidated verification of
> record uses the first's derivation with the second's diagnosis. Two caveats
> belong with this result: it is a single experiment (`n = 1`) on one problem,
> so it supports no general claim about the models; and agreement between two
> solvers is weaker evidence than it looks when both read the same brief —
> they shared one error (an understated counterfactual, off by a factor `L`,
> caught only in adjudication), which is the measurable trace of a common
> blind spot.

---

*Consolidated 17 Aug 2026 from `blind/X.md` (Opus, A−), `blind/Y.md`
(Fable, B+) and `COMPARISON.md` (blind adjudication). No mathematics in this
document originates outside those three files and the frozen brief.*
