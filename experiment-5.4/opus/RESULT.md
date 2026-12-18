# Verification of the Lemma 5.4 majorant matching (solver A)

Everything below is derived from the material in `BRIEF.md` alone. Where a
quantity is not determined by that material I say so explicitly and carry it
symbolically (ground rule 8).

---

## 1. Setup and conventions

### 1.1 Objects

Throughout, the *family* setting of §3.3 / §6 of the brief is in force:

```
q prime, q → ∞;      ε₀ > 0 fixed;      T := (log q)^{2+ε₀};
ℓ := log(qT/2π) = log q + (2+ε₀) log log q − log 2π = (1+o(1)) log q;
λ = λ(q) := 1 − 1/log log q;   L := λℓ;   X := e^L;
I := (T, 2T];   I′ := (T − D₀, 2T + D₀],   D₀ = (3λ/8)²(1+ε₀/4)² ℓ²;
h := 2π/L;   τ_k := T + kh;   d := ⌊LT/2π⌋ = ⌊T/h⌋;
K = K_d, K_∞, K_out as in (5.5); Φ := widehat{φ²} (the transform of φ²); a := L^{-1}∫φ², b := L^{-1}∫φ⁴.
```

Note for later use the two size relations that the brief supplies and that I
will use repeatedly:

```
(S1)   L ≍ ℓ ≍ log q            (λ → 1),
(S2)   log T = (2+ε₀) log log q,      log ℓ = log log q + O(log log q / log q),
(S3)   D₀ ≍ ℓ² ≍ (log q)²,   so D₀/T ≍ (log q)^{−ε₀} → 0,
(S4)   1/h = L/2π ≍ ℓ,   d ≤ LT/2π.
```

(S2) is the single most important arithmetic fact in this verification, and it
is the one place where the notation collision of §3.1 of the brief actually
bites. In [SOURCE], `log T = l + log 2π ≍ l`, so [SOURCE] freely writes `l`
where the proof produced `log T`. **In [ARTICLE] `log T` and `ℓ` are of
completely different orders**: `log T = (2+ε₀) log log q` while
`ℓ ≍ log q`. Every occurrence of "`l`" in Lemma 5.4's proof must therefore be
audited to see whether it is really `ℓ` or really `log T`. It turns out (§4.4
below) that the one occurrence is really `log T`, which is a *gain* of a factor
`≍ log q / log log q` over the naive transcription of [SOURCE]'s bound.

### 1.2 The envelope ψ — and a correction to B.6(a)

The brief offers two candidate envelopes.

* **(2.17)** `ψ_A(r) := min(L, 2/|r|, c_ϱ/(w r²))`, with
  `c_ϱ := 4‖ϱ′‖_∞ + 4‖ϱ″‖₁ ≥ 4`, giving (2.18)
  `Ψ₀ := ∫₀^∞ ψ_A = 4 + 2 log(c_ϱ L / 4w) ≪ log L`.
* **B.6(a)** `ψ_B(r) := ‖φ‖₁ (≤ L) for |r| ≤ 1`, and
  `ψ_B(r) := C_ϱ (1+w|r|)|r|^{−1} e^{−(2/3)√(w|r|)}` for `|r| > 1`,
  `C_ϱ = 2e^{9/2}/I_b ≤ 2.6·10⁴`.

**These are not interchangeable, and the difference is a full factor of `L`.**
For `ψ_B` with `w = 1`,

```
∫₀^∞ ψ_B = ∫₀^1 ‖φ‖₁ dr + ∫_1^∞ C_ϱ(1+r) r^{−1} e^{−(2/3)√r} dr
         = ‖φ‖₁ + O(C_ϱ) = L + O(C_ϱ)   ≍ L,
```

because `‖φ‖₁ ≍ L` (indeed `L − 2w ≤ ‖φ‖₁ ≤ L` by `1_{[−L/2+w,L/2−w]} ≤ φ ≤
1_{[−L/2,L/2]}`), whereas `∫₀^∞ ψ_A = Ψ₀ ≪ log L`. The flat branch of `ψ_B`
extends to `|r| ≤ 1`, but the true transform already obeys `|φ̂(r)| ≤ 2/|r|`
from `|r| ≥ 2/L` onwards; `ψ_B` therefore throws away the whole range
`2/L ≤ |r| ≤ 1`, whose `ψ_A`-mass is `2 log(L/2)` but whose `ψ_B`-mass is
`≈ L`. Since **`Ψ₀` enters `E₁` and `E₂` linearly** (§3, §4), running Lemma
5.4 on the literal `ψ_B` costs a factor `L/log L ≍ log q / log log q` in both
end effects. In §6.3 I show that this loss alone would break (T3) for
`ε₀ ≤ 1` under B.6's own comparison. This is correction **(C1)** below.

**The repair is legitimate and costs nothing.** [ARTICLE]'s window is
`φ(u) = ϱ_B((L/2 − |u|)/w)` with `ϱ_B(x) = I_b^{−1}∫₀^x h(t)h(1−t) dt`, which
is `C^∞`, nondecreasing, `0` on `(−∞,0]`, `1` on `[1,∞)` — i.e. exactly a
legal choice of the profile `ϱ` of [SOURCE] §2.2, which only asks for
`ϱ ∈ C³` nondecreasing with those two boundary conditions. Hence (2.13),
(2.14), (2.16), (2.17), (2.18) apply to [ARTICLE]'s window **verbatim**, with

```
‖ϱ_B′‖_∞ = I_b^{−1} max_{0<x<1} e^{−1/x−1/(1−x)} = e^{−4}/(7.0299·10^{−3}) = 2.6053…,
‖ϱ_B″‖₁  = 2‖ϱ_B′‖_∞ = 5.2106…      (ϱ_B′ rises from 0 to its max and falls back),
c_ϱ = 4‖ϱ_B′‖_∞ + 4‖ϱ_B″‖₁ = 31.26… ≤ 31.3.
```

Taking `w = 1` (permitted by (2.11) once `L ≥ 8`), this gives the fully
explicit

```
(E)    ψ(r) := min{ L, 2/|r|, c_ϱ/r², C_ϱ(1+|r|)|r|^{−1}e^{−(2/3)√|r|} },
       Ψ₀ = ∫₀^∞ ψ ≤ 4 + 2 log(c_ϱ L/4) = 2 log L + 8.11…  ≤ 2 log L + 9,
       ∫_Δ^∞ ψ ≤ min(Ψ₀, c_ϱ/Δ)   for every Δ > 0.
```

`ψ` in (E) is a valid envelope for `|φ̂|` and for `|Φ|` because each of the
four branches individually is (the first three by (2.17), the fourth by A.3),
and I use (E) from here on. **Every occurrence of `ψ`, `Ψ₀`, `c_ϱ` below is
this one.** The stretched-exponential branch is never actually needed for
(T1)–(T3); it is needed only for the `D₀`-margin statement of the Corollary
(tail) (see §4.6). I flag this because B.6 asserts that the `τ`-growth of `B̄`
"is absorbed by the stretched-exponential envelope" — true but over-strong:
the `c_ϱ/r²` branch alone absorbs it, exactly as in [SOURCE]'s own `E₂`.

### 1.3 The majorant B̄, made explicit

Lemma F(iv) gives, for every `τ ∈ ℝ`, `q ≥ 5` prime, `2 ≤ X < q/2`:

```
B̄(τ) ≤ (1/2π)( log(q(2+|τ|)/2π) + 5 ) + (1/π)(1 + 1/(q−2))^{1/2} √(L(L+2)).
```

Since `T ≥ 1`, `log(q(2+|τ|)/2π) = ℓ + log(2/T + |τ|/T) ≤ ℓ + log(2 + |τ|/T)`,
and `√(L(L+2)) ≤ L + 1 ≤ λℓ + 1`. With `1/2π = 0.15916`, `1/π = 0.31831`:

```
(B̄)   B̄(τ) ≤ 0.15916(ℓ + log(2+|τ|/T)) + 0.31831 λℓ + 1.12
            ≤ 0.4775 β(τ) + 1.12 ≤ ½ β(τ)   for ℓ ≥ 51,
       where   β(τ) := ℓ + log(2 + |τ|/T).
```

So I fix once and for all

```
(M)    |W(τ,τ′)| = |avg_χ[ν_χ(τ)ν_χ(τ′)]| ≤ B̄(τ)B̄(τ′) ≤ ¼ β(τ)β(τ′),
```

valid for all `(τ,τ′) ∈ ℝ²` once `q ≥ q₀ := e^{51}` and `X < q/2` (B.4
guarantees the latter for `q ≥ q₀(ε₀)`; I carry `q ≥ q₀(ε₀)` as a standing
hypothesis, noting B.4's own warning that the `X < q/2` criterion *fails* for
`log q ∈ [8,32]` at `ε₀ = 2`, so `q₀` genuinely depends on `ε₀`).

Two consequences used constantly:

```
(M1)   on I  (|τ| ≤ 2T):     β(τ) ≤ ℓ + log 4,      B̄(τ) ≤ 0.478 ℓ (1+o(1));
(M2)   on |τ| ≤ 4T:          β(τ) ≤ ℓ + log 6;
(M3)   on |τ| ≥ T:           β(τ) ≤ ℓ + log(2 + |τ|/T) ≤ ℓ + log(3|τ|/T).
```

`(M1)` is the exact analogue of "`|ν|,|ν′| ≤ B` on `I`"; `(M2)`,`(M3)` are the
exact analogues of "`|ν_X(τ)| ≤ B` for `|τ| ≤ 4T`" and
"`|ν_X(τ)| ≤ B + log⁺(|τ|/4T)`" of (5.4). **The whole substitution is: `B` is
replaced by `≈ ℓ/2` on bounded ranges, and `B + log⁺(·)` by `≈ ½(ℓ + log(·))`
on the unbounded range.** In particular no `√X` survives anywhere in the size
bookkeeping.

### 1.4 Symbolic constants carried

`c_ϱ ≤ 31.3` (the *[SOURCE]* `c_ϱ`, the `r^{−2}`-branch constant — **not**
[ARTICLE]'s exponent constant `2/3`, per §3.1 of the brief); `C_ϱ ≤ 2.6·10⁴`
(the Gevrey prefactor, used only in §4.6); `a, b ∈ [1 − 2w/L, 1]`; `w = 1`;
`q₀ = q₀(ε₀)`.

---

## 2. Line-by-line pass through Lemma 5.4

I take the displays of §4.5 of the brief in the order printed. For each I give
its status under the substitution `|νν′| ≤ B²  ⟶  |W| ≤ B̄(τ)B̄(τ′)`.

### 2.0 The statement itself

> `tr G̃² = M + O(L l log l (l² + X))`, `M := ∬_{I×I} Φ(τ−τ′)² ν_X(τ)ν_X(τ′)`.

**Status: modified.** In the family setting the object is
`avg_χ tr G̃_χ²`, the main term is
`M := ∬_{I×I} Φ(τ−τ′)² W(τ,τ′) dτ dτ′`, and the error term loses its `X`
and acquires the corrected logarithm (§3, §4):

```
avg_χ tr G̃_χ² = M + O( c_ϱ L ℓ² (log L)(1 + log T) ).
```

(Dividing the `L²`-scaled bound of §3–§4 by `L²`.) Note that `X` disappears —
this is exactly (R2)'s point — and that the `l` of [SOURCE]'s `L l log l`
becomes `log T`, not `ℓ`.

### 2.1 "Write the right-hand side of (5.6) as ∬_{I×I}K_∞²νν′ + E₁ + E₂"

> `E₁ := ∬_{I×I}(K² − K_∞²)νν′`, `E₂ := ∬_{(I×I)^c} K² νν′`,
> `∬_{I×I}K_∞²νν′ = L² M`.

**Status: survives, and it is *this* split — not B.6's — that must be used.**
The identity is pure algebra plus the domain decomposition
`ℝ² = (I×I) ⊔ (I×I)^c` and `K² = K_∞² + (K² − K_∞²)`, applied to the averaged
integrand `W`. It is licensed once each of the three pieces is absolutely
convergent, which §5 establishes.

**Correction (C2).** B.6 writes instead
`E₁ := ∬_{ℝ²}(K_d² − K_∞²)ν(τ)ν(τ′) dτ dτ′`. **This display is ill-defined:
it is `∞ − ∞`.** Indeed

* `∬_{ℝ²} K_d² |W| ≤ aL² Σ_{k<d} (∫_ℝ ψ(τ−τ_k) B̄(τ) dτ)² < ∞` (finitely many
  `k`, each factor finite by §5.2), so `∬_{ℝ²}K_d² W` is finite;
* but `∬_{ℝ²} K_∞² W = L² ∬_{ℝ²} Φ(τ−τ′)² W(τ,τ′) dτ dτ′` is **infinite**.
  Substituting `x = τ − τ′` and using that the archimedean part of `W` is
  bounded below on the diagonal — `avg_χ[μ_{κ(χ)}(τ)μ_{κ(χ)}(τ−x)] ≥
  (1/2π)² log²(q|τ|/2π)·(1+o(1)) → ∞` as `|τ| → ∞` for fixed `x` (Lemma F(iv)
  / B.3 Step 6, `Re ψ` increasing in `|τ|`, `μ_κ > 0` for `|τ| ≥ 1`) — the
  inner integral `∫_ℝ W(τ, τ−x) dτ` diverges for every `x`, while
  `∫_ℝ Φ(x)² dx = 2πbL > 0`.

So the region for `E₁` **must** be a bounded window. [SOURCE]'s `I × I` works;
`ℝ²` does not. This is a bookkeeping error in B.6, not a fatal one, because
[SOURCE]'s split is available and gives the claimed bound. See §4.6 for the
`I` versus `I′` question, which is *not* neutral either.

### 2.2 "By (5.7), `|K² − K_∞²| = |K_out||K + K_∞| ≤ 2aL²|K_out|`"

**Status: survives unchanged.** Purely a kernel statement; contains no `ν`.
`|K| ≤ aL²` and `|K_∞| ≤ aL²` are (5.7), which rest on Cauchy–Schwarz and
Lemma 2.2 (`Σ_{k∈ℤ}φ̂(τ−τ_k)² = aL²`), both of which are properties of `φ`
alone and hold verbatim for [ARTICLE]'s Gevrey window (which is a legal `ϱ`,
§1.2). Nothing about the family enters.

### 2.3 "and `|ν|, |ν′| ≤ B` on `I` by (5.4)"

**Status: this is the first of the two places flagged in §6 of the brief, and
it survives in modified form.** It becomes, by (M) + (M1),

```
|W(τ,τ′)| ≤ B̄(τ)B̄(τ′) ≤ ¼(ℓ + log 4)²    for (τ,τ′) ∈ I × I,
```

i.e. `B² ⟶ ¼(ℓ+log4)² = (ℓ²/4)(1+o(1))`. **On `I × I` the majorant is
uniform**: `B̄` grows only logarithmically in `|τ|/T` and `|τ| ≤ 2T` on `I`, so
the growth contributes an additive `log 4`, not a factor. There is no envelope
integral to perform against a growing weight *at all* in `E₁`. The `√X` of
`B := l + 4√X` is gone: `0.478 ℓ` replaces it. Lemma F(iv)'s own numerical
form gives the sharper `B̄(τ)² ≤ 0.229 ℓ²` (or `0.148 ℓ²` with the sharp
`L²/2`); I use the cruder `¼ β²` to keep the constants uniform.

### 2.4 "`|E₁| ≤ 2L²B² Σ_{k∉[0,d)} (∫_I ψ(τ−τ_k) dτ)²`"

**Status: survives in modified form**, with `B²` replaced by `¼(ℓ+log4)²`:

```
|E₁| ≤ 2aL² ∬_{I×I} |K_out(τ,τ′)| B̄(τ)B̄(τ′) dτ dτ′
     ≤ 2L² Σ_{k∉[0,d)} ( ∫_I ψ(τ−τ_k) B̄(τ) dτ )²        [Tonelli, §5.3]
     ≤ ½ L² (ℓ + log 4)² Σ_{k∉[0,d)} ( ∫_I ψ(τ−τ_k) dτ )² .
```

The passage from the second to the third line is where the product structure
of the majorant is essential: `|K_out| ≤ Σ_{k∉[0,d)} ψ(τ−τ_k)ψ(τ′−τ_k)` is a
sum of *rank-one* kernels, and `B̄(τ)B̄(τ′)` is itself rank one, so each term
of the `k`-sum factorises into a square of a one-variable integral exactly as
in [SOURCE]. Had the family majorant not been a product — had one tried to use
`avg_χ ν_χ(τ)ν_χ(τ′)` directly without Cauchy–Schwarz over the family — this
step would not factorise. This is the precise technical reason (R2)'s
"Cauchy–Schwarz over the family first" is not optional.

### 2.5 The geometry: "For `k = −j` … `dist(τ_k, I) = jh`; for `k = d+1+j` … `τ_k ≥ 2T + jh`"

**Status: survives unchanged.** Pure lattice geometry: `τ_{−j} = T − jh` so
`dist(τ_{−j}, I) = jh`; and `T + (d+1)h > T + T = 2T` since `d = ⌊T/h⌋`, so
`τ_{d+1+j} ≥ 2T + jh`. The two exceptional indices `k = d` (for which
`τ_d ≤ 2T`, i.e. `τ_d ∈ I`, distance `0`) and `k = d+1` are handled by the
crude `∫_I ψ ≤ ∫_ℝ ψ = 2Ψ₀`. Independent of `ν`.

### 2.6 "`∫_Δ^∞ ψ ≤ min(Ψ₀, c_ϱ/(wΔ)) ≤ min(Ψ₀, c_ϱ/Δ)`"

**Status: survives unchanged**, with the envelope (E) and `w = 1`: the first
bound is `∫_Δ^∞ ψ ≤ ∫_0^∞ ψ = Ψ₀`, the second is
`∫_Δ^∞ c_ϱ r^{−2} dr = c_ϱ/Δ`. Independent of `ν`. **This is the only decay
property of `ψ` that `E₁` uses**, and it is a property of the `c_ϱ/r²` branch;
the Gevrey branch is not needed.

### 2.7 "`Σ_{k∉[0,d)}(∫_Iψ)² ≤ 2(2Ψ₀)² + 2Σ_{j≥1}min(Ψ₀, c_ϱ/(jh))² ≤ 10Ψ₀² + 6c_ϱΨ₀/h ≪ L log L`"

**Status: survives unchanged** (no `ν` appears). I re-verify the arithmetic
because the final log-count depends on it. Put `j₀ := c_ϱ/(hΨ₀) = c_ϱ L/(2πΨ₀)`,
which is `≫ 1` here (`c_ϱ L/(2π(2 log L + 9))→∞`). Then

```
2 Σ_{j≥1} min(Ψ₀, c_ϱ/(jh))²
   ≤ 2 [ Σ_{j ≤ j₀} Ψ₀² + (c_ϱ/h)² Σ_{j > j₀} j^{−2} ]
   ≤ 2 [ j₀ Ψ₀² + (c_ϱ/h)² · j₀^{−1} ]
   = 2 [ c_ϱΨ₀/h + c_ϱΨ₀/h ] = 4 c_ϱ Ψ₀ / h   ≤ 6 c_ϱ Ψ₀ / h,
```

and `2(2Ψ₀)² = 8Ψ₀² ≤ 10Ψ₀²`. (If `j₀ < 1` the first bracket is empty and
`2(c_ϱ/h)²Σ_{j≥1}j^{−2} = (π²/3)(c_ϱ/h)² ≤ 3.3 c_ϱΨ₀/h` since then
`c_ϱ/h < Ψ₀`.) With `1/h = L/2π`,

```
Σ_{k∉[0,d)} (∫_I ψ(τ−τ_k) dτ)²  ≤  10 Ψ₀² + (3/π) c_ϱ Ψ₀ L
                                =  (3/π) c_ϱ Ψ₀ L (1 + o(1)),
```

since `Ψ₀ ≪ log L = o(L)`. **Named logarithm: `Ψ₀`, and `Ψ₀` only.** It enters
*linearly*. Explicitly `Ψ₀ ≤ 2 log L + 9` by (E). "`≪ L log L`" is confirmed.

### 2.8 "Thus `|E₁| ≪ L³B² log L`"

**Status: survives in modified form**, `B² ⟶ ¼ℓ²(1+o(1))`. Combining 2.4 and
2.7,

```
|E₁| ≤ ½ L² (ℓ+log4)² · (3/π) c_ϱ Ψ₀ L (1+o(1))
     = (3 c_ϱ / 2π) L³ ℓ² Ψ₀ (1+o(1)) .
```

Full accounting in §3.

### 2.9 "*Bound for `E₂`.* By symmetry `|E₂| ≤ 2∫_{τ∉I}∫_{τ′∈ℝ}K²|νν′|`"

**Status: survives in modified form.** `(I×I)^c ⊆ {τ ∉ I} ∪ {τ′ ∉ I}` (as
subsets of `ℝ²`, with each set meaning `{(τ,τ′) : ·}` and `τ′` resp. `τ`
free). Both `K(τ,τ′)²` and the majorant `B̄(τ)B̄(τ′)` are symmetric under
`(τ,τ′) ↦ (τ′,τ)`, so the two contributions have equal bounds and

```
|E₂| ≤ 2 ∫_{τ ∉ I} ∫_{τ′ ∈ ℝ} K(τ,τ′)² B̄(τ) B̄(τ′) dτ′ dτ .
```

The symmetry of `W` is inherited from `W(τ,τ′) = avg_χ[ν_χ(τ)ν_χ(τ′)]`
(each `ν_χ` real-valued, B.1(a)), and the symmetry of `B̄(τ)B̄(τ′)` is
manifest. **Survives.**

### 2.10 "Using `K² ≤ aL²|K| ≤ L² Σ_{k<d} ψ(τ−τ_k)ψ(τ′−τ_k)`" and the resulting product display

> `|E₂| ≤ 2L² Σ_{k<d} (∫_{τ∉I}ψ(τ−τ_k)|ν_X(τ)|dτ)(∫_ℝ ψ(τ′−τ_k)|ν_X(τ′)|dτ′)`

**Status: survives in modified form**, with `|ν_X|` replaced by `B̄`
in each factor:

```
|E₂| ≤ 2L² Σ_{k<d} ( ∫_{τ∉I} ψ(τ−τ_k) B̄(τ) dτ ) ( ∫_ℝ ψ(τ′−τ_k) B̄(τ′) dτ′ ).
```

Again the rank-one structure of both `K`-majorant and `B̄`-majorant is what
makes the double integral factorise term by term. `a ≤ 1` by (2.14).
Justification of the `k`-sum/integral interchange: §5.3.

### 2.11 "In the second factor, the range `|τ′−τ_k| ≤ 2T` … contributes at most `2Ψ₀B`"

**Status: survives in modified form.** `τ_k ∈ [T,2T]` and `|τ′ − τ_k| ≤ 2T`
give `|τ′| ≤ 4T`, so `β(τ′) ≤ ℓ + log 6` by (M2) and `B̄(τ′) ≤ ½(ℓ+log6)`:

```
∫_{|τ′−τ_k| ≤ 2T} ψ(τ′−τ_k) B̄(τ′) dτ′ ≤ ½(ℓ + log 6) ∫_ℝ ψ = Ψ₀ (ℓ + log 6).
```

`B ⟶ ½(ℓ+log6)`; the constant `2Ψ₀B` becomes `Ψ₀(ℓ+log6)`.

### 2.12 "on `|τ′−τ_k| =: r > 2T` we have `|τ′| ≤ 2r`, `|ν_X(τ′)| ≤ B + log(r/T)` and `ψ(r) ≤ c_ϱ r^{−2}`, contributing `≪ B/T`"

**Status: survives in modified form — and this is the first genuine "growing
weight against the envelope" integral. It converges, with the claimed size.**
For `r > 2T ≥ 2|τ_k|/2`, `|τ′| ≤ |τ_k| + r ≤ 2T + r ≤ 2r`, hence
`2 + |τ′|/T ≤ 2 + 2r/T ≤ 4r/T` (using `r > 2T > T`), so by (M3)
`B̄(τ′) ≤ ½(ℓ + log(4r/T))`. Then

```
∫_{|τ′−τ_k|>2T} ψ(τ′−τ_k)B̄(τ′)dτ′ ≤ 2·½ ∫_{2T}^∞ (c_ϱ/r²)(ℓ + log(4r/T)) dr
   = c_ϱ [ ℓ/(2T) + T^{−1}∫_2^∞ u^{−2} log(4u) du ]      (r = uT)
   = c_ϱ [ ℓ/(2T) + (1 + log 8)/(2T) ]
   = (c_ϱ/2T)( ℓ + 1 + log 8 ) ,
```

using the elementary `∫_2^∞ u^{−2}log(4u)du = [−(log 4u + 1)/u]_2^∞ =
(log 8 + 1)/2`. **Named logarithm: none new** — the `log(4r/T)` growth
integrates against `c_ϱ r^{−2}` to a *constant* multiple of `1/T`; it produces
no logarithm of `L`, `ℓ`, `T` or `q`. In [SOURCE] this contributed `≪ B/T`;
here it contributes `≪ c_ϱ ℓ/T`, which is smaller than the previous display's
`Ψ₀ ℓ` by a factor `≍ c_ϱ/(Ψ₀ T)`. **This is the concrete verification of
B.6's phrase "the growth is absorbed by the envelope", and it is absorbed by
the `c_ϱ/r²` branch alone.**

### 2.13 "So the second factor is `≤ 3Ψ₀B` uniformly in `k`"

**Status: survives in modified form**, uniformly in `0 ≤ k < d`:

```
F₂ := max_{0≤k<d} ∫_ℝ ψ(τ′−τ_k) B̄(τ′) dτ′
    ≤ Ψ₀(ℓ + log 6) + (c_ϱ/2T)(ℓ + 1 + log 8)
    = Ψ₀ ℓ (1 + o(1))  ≤  2 Ψ₀ ℓ    (q ≥ q₀).
```

`3Ψ₀B ⟶ 2Ψ₀ℓ`. **Named logarithm: `Ψ₀`.**

### 2.14 "The sum over `k` of the first factor equals `∫_{τ∉I}|ν_X(τ)|σ(τ)dτ` with `σ(τ) := Σ_{k<d}ψ(τ−τ_k)`"

**Status: survives in modified form**, `|ν_X| ⟶ B̄`:

```
Σ_{k<d} ∫_{τ∉I} ψ(τ−τ_k) B̄(τ) dτ = ∫_{τ∉I} B̄(τ) σ(τ) dτ ,
```

a finite-sum/integral interchange with nonnegative integrand (Tonelli; §5.3).

### 2.15 "`σ(τ) ≤ Σ_{j≥0}ψ(Δ+jh) ≤ ψ(Δ) + (1/h)∫_Δ^∞ψ ≤ ψ(Δ) + (L/2π)min(Ψ₀,c_ϱ/Δ)` and `σ(τ) ≤ dψ(Δ) ≤ dc_ϱ/Δ²`"

**Status: survives unchanged.** Pure lattice/monotonicity: for `τ ∉ I` with
`Δ := dist(τ,I)`, the numbers `|τ − τ_k|`, `0 ≤ k < d`, sorted increasingly,
are `≥ Δ, Δ+h, Δ+2h, …`, and `ψ` of (E) is nonincreasing on `[0,∞)` (each of
its four branches is, and a min of nonincreasing functions is nonincreasing —
note `C_ϱ(1+r)r^{−1}e^{−(2/3)√r}` is nonincreasing for `r ≥ 1`, and where it
is not the `min` with `c_ϱ/r²` and `2/r` governs; monotonicity of the min is
all that is used). Hence `Σ_{j≥0}ψ(Δ+jh) ≤ ψ(Δ) + h^{−1}∫_Δ^∞ψ`. The second
bound uses `#{k} = d` and `ψ ≤ c_ϱ/r²`. No `ν` enters. `1/h = L/2π`.

### 2.16 "On `Δ ≤ 2T` … `∫|ν_X|σ ≤ 2B[Ψ₀ + (L/2π)(c_ϱ + c_ϱ log(2TΨ₀/c_ϱ))] ≤ 2B(Ψ₀ + c_ϱ L log T)`"

**Status: survives in modified form. This is the step that produces `log T`,
and it is the step [SOURCE] silently records as `l`.** If `τ ∉ I` and
`Δ ≤ 2T` then `τ ∈ [−T, T] ∪ [2T, 4T]`, so `|τ| ≤ 4T` and (M2) gives
`B̄(τ) ≤ ½(ℓ + log 6)`. Splitting the `Δ`-integral at `Δ₁ := c_ϱ/Ψ₀`:

```
∫_{τ∉I, Δ≤2T} B̄ σ  ≤  ½(ℓ+log6) · 2 ∫_0^{2T} [ ψ(Δ) + (L/2π) min(Ψ₀, c_ϱ/Δ) ] dΔ
   ≤ (ℓ+log6) [ Ψ₀ + (L/2π)( Ψ₀Δ₁ + c_ϱ log(2T/Δ₁) ) ]
   = (ℓ+log6) [ Ψ₀ + (c_ϱ L/2π)( 1 + log(2TΨ₀/c_ϱ) ) ] .
```

(The factor `2` is the two sides of `I`; `∫_0^{2T}ψ(Δ)dΔ ≤ Ψ₀`.) Expanding
the logarithm,

```
log(2TΨ₀/c_ϱ) = log T + log Ψ₀ + log(2/c_ϱ) ≤ log T + log Ψ₀ .
```

**Named logarithms, two of them:**

* **`log T`** — produced by the upper limit `2T` of the `Δ`-integral against
  the `c_ϱ/Δ` tail of `h^{−1}∫_Δ^∞ψ`. In the family
  `log T = (2+ε₀) log log q`, **not** `≍ ℓ`.
* **`log Ψ₀`** — produced by the split point `Δ₁ = c_ϱ/Ψ₀`. Bounded by
  `log(2 log L + 9) = log log L + O(1) ≤ log log ℓ + O(1) = log log log q + O(1)`.

So this piece is `≤ (ℓ+log6)(c_ϱL/2π)(1 + log T + log Ψ₀)(1+o(1))`.

### 2.17 "on `Δ > 2T` … `≤ 2∫_{2T}^∞ dc_ϱ(B+log(Δ/T))Δ^{−2}dΔ ≪ c_ϱ L B`"

**Status: survives in modified form. This is the second growing-weight
envelope integral, and it also converges with the claimed size.** For `τ ∉ I`
with `Δ > 2T`: if `τ > 2T` then `τ = Δ + 2T < 2Δ`; if `τ < T` then
`|τ| = Δ − T < Δ`. Either way `|τ| ≤ 2Δ`, so `2 + |τ|/T ≤ 2 + 2Δ/T ≤ 4Δ/T`
(as `Δ > 2T > T`) and (M3) gives `B̄(τ) ≤ ½(ℓ + log(4Δ/T))`. With
`σ ≤ d c_ϱ Δ^{−2}` and `d ≤ LT/2π`,

```
∫_{τ∉I, Δ>2T} B̄ σ ≤ 2·½ ∫_{2T}^∞ d c_ϱ Δ^{−2}( ℓ + log(4Δ/T) ) dΔ
   = d c_ϱ (ℓ + 1 + log 8)/(2T)          [same u-substitution as 2.12]
   ≤ (c_ϱ L/4π)( ℓ + 1 + log 8 ) .
```

**Named logarithm: none new.** As in 2.12 the `log(4Δ/T)` growth costs an
additive absolute constant, not a factor. `≪ c_ϱ L B ⟶ ≪ c_ϱ L ℓ`, and this
piece is *smaller* than 2.16's by a factor `≍ log T`.

### 2.18 "Hence `∫_{τ∉I}|ν_X|σ ≪ B L l` and `|E₂| ≪ L²·Ψ₀B·BLl ≪ L³B²l log L`"

**Status: survives in modified form, with `l ⟶ log T` and `B ⟶ ℓ/2`.**
Adding 2.16 and 2.17 (the `Ψ₀` term and the `(ℓ+1+log8)` terms are lower
order):

```
∫_{τ∉I} B̄ σ ≤ (c_ϱ L ℓ/2π)( 1 + log T + log Ψ₀ )(1 + o(1)) .
```

The transcription `≪ BLl` is correct in [SOURCE] because there `log T ≍ l`; it
is **not** correct in [ARTICLE], where it would over-count by `ℓ/log T ≍
log q/log log q`. Then, by 2.13 + 2.14,

```
|E₂| ≤ 2L² · F₂ · ∫_{τ∉I} B̄σ
     ≤ 2L² · Ψ₀ℓ(1+o(1)) · (c_ϱ L ℓ/2π)(1 + log T + log Ψ₀)(1+o(1))
     = (c_ϱ/π) L³ ℓ² Ψ₀ ( 1 + log T + log Ψ₀ ) (1 + o(1)) .
```

### 2.19 "Together, `L² tr G̃² = L² M + O(L³B²l log L)`; divide by `L²` and use `B² ≪ l² + X`, `log L ≤ log l`"

**Status: survives in modified form.** `B² ≪ l² + X` is replaced by
`sup_I B̄² ≤ ¼(ℓ+log4)²`; the `X` term is *deleted*, which is the entire point
of (R2). `log L ≤ log ℓ` still holds since `L = λℓ` with `λ ≤ 1`. The `l` in
`O(L³B²l log L)` is `log T`. Final form in §6.4.

## 3. The bound for `E₁`

### 3.1 Derivation

```
E₁ = ∬_{I×I} ( K(τ,τ′)² − K_∞(τ,τ′)² ) W(τ,τ′) dτ dτ′ ,
     W(τ,τ′) = avg_χ[ ν_χ(τ) ν_χ(τ′) ].
```

Step (i) — kernel (2.2 above, i.e. §2.2): `|K² − K_∞²| ≤ 2aL²|K_out| ≤ 2L²|K_out|`.

Step (ii) — majorant (§2.3): `|W| ≤ B̄(τ)B̄(τ′) ≤ ¼ β(τ)β(τ′)`, and on `I×I`,
`β ≤ ℓ + log 4`.

Step (iii) — rank-one expansion and Tonelli (§5.3):

```
∬_{I×I} |K_out| β(τ)β(τ′) ≤ Σ_{k ∉ [0,d)} ( ∫_I ψ(τ−τ_k) β(τ) dτ )²
                          ≤ (ℓ+log4)² Σ_{k ∉ [0,d)} ( ∫_I ψ(τ−τ_k) dτ )² .
```

Step (iv) — the lattice-tail sum (§2.7):

```
Σ_{k ∉ [0,d)} ( ∫_I ψ(τ−τ_k) dτ )²  ≤ 10 Ψ₀² + (3/π) c_ϱ Ψ₀ L .
```

Collecting,

```
(E₁-final)   |E₁| ≤ ½ L² (ℓ + log 4)² [ 10 Ψ₀² + (3/π) c_ϱ Ψ₀ L ]
                  ≤ (3 c_ϱ / 2π) · L³ ℓ² Ψ₀ · (1 + o(1)) ,
```

the `o(1)` being `O(log 4/ℓ) + O(Ψ₀/(c_ϱ L))`, both `O(1/log log q)` at worst.

### 3.2 The logarithms of `E₁`, named and bounded

There is exactly **one** logarithmic factor in `E₁`, and it is
`Ψ₀ = ∫_0^∞ ψ`. It arises **twice**, both times inside §2.7:

1. in the two exceptional terms `k = d, d+1`, as `(∫_ℝψ)² = 4Ψ₀²`; this is the
   `10Ψ₀²` and it is *not* the dominant term;
2. in the `j`-sum `2Σ_{j≥1}min(Ψ₀, c_ϱ/(jh))² ≤ 4c_ϱΨ₀/h`, where it appears
   **linearly** together with `1/h = L/2π`; this is the dominant term.

By (2.18) and the explicit constants of §1.2,

```
Ψ₀ = 4 + 2 log(c_ϱ L / 4w) = 4 + 2 log(c_ϱ/4) + 2 log L
   ≤ 2 log L + 8.12  ≤ 2 log L + 9      (w = 1, c_ϱ ≤ 31.3),
and   log L = log(λ ℓ) ≤ log ℓ = log log q + O( log log q / log q ).
```

No other logarithm occurs in `E₁`. In particular **no `log T` and no `ℓ` beyond
the explicit `ℓ²`**. Hence, with `α, β, γ` written out,

```
|E₁| ≤ (3c_ϱ/π) · L³ ℓ² (log L)  ·(1+o(1))     [α = 3, β = 2, γ = 1]
     ≤ 30 · L³ ℓ² log ℓ                          for q ≥ q₀ .
```

### 3.3 Why the growing weight causes no trouble in `E₁`

Because `E₁`'s region is `I × I` and `I ⊂ [T, 2T]`, `B̄` is evaluated only
where `log(2 + |τ|/T) ≤ log 4`. **`E₁` contains no envelope integral against a
growing weight at all.** The entire "not uniform on `ℝ²`" difficulty flagged in
B.5 and B.6 is confined to `E₂`. This is the single most important structural
observation of this verification, and it is why (C2) (§2.1) matters: B.6's
`ℝ²` region would have moved the difficulty into `E₁` as well — and, worse,
would have made `E₁` divergent.

---

## 4. The bound for `E₂`

### 4.1 Derivation

```
E₂ = ∬_{(I×I)^c} K(τ,τ′)² W(τ,τ′) dτ dτ′ .
```

Step (i) — symmetry (§2.9): `|E₂| ≤ 2∫_{τ∉I}∫_{τ′∈ℝ}K² B̄(τ)B̄(τ′)`.

Step (ii) — kernel (§2.10): `K² ≤ aL²|K| ≤ L² Σ_{k<d}ψ(τ−τ_k)ψ(τ′−τ_k)`.

Step (iii) — factorisation + Tonelli (§5.3):

```
|E₂| ≤ 2L² Σ_{k<d} ( ∫_{τ∉I} ψ(τ−τ_k)B̄(τ)dτ ) ( ∫_ℝ ψ(τ′−τ_k)B̄(τ′)dτ′ )
     ≤ 2L² · F₂ · ∫_{τ∉I} B̄(τ) σ(τ) dτ ,        σ(τ) = Σ_{k<d} ψ(τ−τ_k).
```

Step (iv) — second factor `F₂` (§2.11 + §2.12):

```
F₂ ≤ Ψ₀ (ℓ + log 6)  +  (c_ϱ/2T)( ℓ + 1 + log 8 )   =  Ψ₀ ℓ (1 + o(1)) .
```

Step (v) — first factor (§2.15 – §2.17):

```
∫_{τ∉I} B̄ σ ≤ (ℓ+log6)[ Ψ₀ + (c_ϱL/2π)(1 + log T + log Ψ₀) ]
              + (c_ϱ L/4π)( ℓ + 1 + log 8 )
            = (c_ϱ L ℓ / 2π)( 1 + log T + log Ψ₀ )(1 + o(1)) .
```

Collecting,

```
(E₂-final)   |E₂| ≤ (c_ϱ/π) · L³ ℓ² Ψ₀ · ( 1 + log T + log Ψ₀ ) · (1 + o(1)) .
```

### 4.2 The logarithms of `E₂`, named and bounded

There are exactly **three** logarithmic factors, of which two are genuinely of
size `log log q` and one is `log log log q`:

| # | factor | where it is produced | explicit bound |
| --- | --- | --- | --- |
| L1 | `Ψ₀` | (a) `∫_ℝψ = 2Ψ₀` in the second factor `F₂` (§2.11); (b) `ψ(Δ)` and the `min(Ψ₀,·)` branch of `h^{−1}∫_Δ^∞ψ` in `σ` (§2.15–§2.16) | `Ψ₀ ≤ 2 log L + 9 ≤ 2 log ℓ + 9 = 2 log log q + O(1)` |
| L2 | `log T` | the `Δ`-integral `∫_{Δ₁}^{2T} c_ϱ dΔ/Δ` of the `c_ϱ/Δ` branch of `h^{−1}∫_Δ^∞ψ`, over the near region `Δ ≤ 2T` (§2.16) | `log T = (2+ε₀) log log q` **exactly** |
| L3 | `log Ψ₀` | the split point `Δ₁ = c_ϱ/Ψ₀` of the same `Δ`-integral (§2.16) | `log Ψ₀ ≤ log(2 log L + 9) = log log log q + O(1)` |

and **no others**. In particular:

* the two unbounded-region integrals (§2.12, §2.17), which are the ones B.5
  singles out as "the single genuinely open item", produce **no logarithm at
  all** — the growing weight `ℓ + log(4r/T)` integrated against `c_ϱ r^{−2}`
  from `2T` to `∞` yields `(c_ϱ/2T)(ℓ + 1 + log 8)`, i.e. an additive absolute
  constant `1 + log 8` beside `ℓ`, damped by `1/T`;
* there is **no** `log q`-sized logarithm anywhere. [SOURCE]'s `l` in
  "`∫|ν_X|σ ≪ BLl`" is L2 = `log T`, which in [ARTICLE] is `log log q`-sized,
  not `log q`-sized;
* there is **no** `√X` and no positive power of `q` (see §4.3).

Hence, with exponents written out (using `log T ≤ (2+ε₀) log ℓ (1+o(1))` and
`log Ψ₀ = o(log ℓ)`):

```
|E₂| ≤ (2 c_ϱ/π)(2+ε₀) · L³ ℓ² (log L)¹ (log ℓ)¹ · (1+o(1))
     [α = 3, β = 2, γ = 1, δ = 1]
     ≤ 20 (2+ε₀) · L³ ℓ² (log ℓ)²          for q ≥ q₀(ε₀) .
```

### 4.3 The strip factor of A.4 — it never enters

A.4 supplies `|φ̂(r − iy)| ≤ e^{L|y|/2}·(…) ≤ X^{1/4}(…)` for `|Im z| ≤ 1/2`,
i.e. a factor `X^{1/2}` after squaring. **No step of Lemma 5.4's proof, before
or after the substitution, evaluates `φ̂` off the real axis.** The proof enters
through (2.20)'s *second* expression, `G_{kl} = ∫_ℝ φ̂(τ−τ_k)φ̂(τ−τ_l)ν_X(τ)dτ`,
in which the arguments of `φ̂` are real; the zero-sum expression
`Σ_ρ m_ρ φ̂(γ_ρ−τ_k)φ̂(γ_ρ−τ_l)`, whose `γ_ρ` may be off the line, is used only
to *define* `G` and is never re-opened (as §4.0 of the brief says). Therefore
`X^{1/2}` never multiplies anything, and no positive power of `q` can enter
through A.4. Recorded here because it is the one remaining route by which a
power of `q` could have re-appeared after `B` was replaced by `B̄`.

### 4.4 Where `√X` does still appear — and why it is harmless

`√X` survives in exactly one place: the *qualitative* absolute-convergence
statement used to license the interchanges (§5.1, §5.2), where the
per-character bound `|ν_χ(τ)| ≤ (1/2π)(ℓ + log(2+|τ|/T) + 5) + (3/π)√X` is
invoked. That statement is of the form "the integral is finite", not "the
integral is small"; the value `(3/π)√X` never propagates into any size bound,
because the size bounds are all run on `W` after the average is taken. This is
precisely B.6's assertion, and it is correct.

### 4.5 `E₂` under the truncation window `I′` rather than `I`

If the truncation is to `I′ = (T−D₀, 2T+D₀]` (`D₀ ≍ ℓ²`), `E₂` only improves.
For `τ ∉ I′` the distance from `τ` to the *lattice* `{τ_k}_{k<d} ⊂ (T,2T]` is
`≥ Δ′ + D₀` where `Δ′ := dist(τ, I′)`, so §2.15 gives
`σ(τ) ≤ ψ(Δ′+D₀) + (L/2π)min(Ψ₀, c_ϱ/(Δ′+D₀))`, and §2.16 becomes

```
∫_0^{2T} (L/2π) c_ϱ /(Δ′+D₀) dΔ′ = (c_ϱ L/2π) log( (2T+D₀)/D₀ )
   = (c_ϱ L/2π) ( log T − 2 log ℓ + O(1) )
   = (c_ϱ L/2π) ( ε₀ log log q + O(1) ) ,
```

using `D₀ ≍ ℓ²` and (S2), (S3). So **L2 improves from `(2+ε₀)log log q` to
`ε₀ log log q + O(1)`**; the `min`'s `Ψ₀`-branch disappears entirely (since
`D₀ ≍ ℓ² ≫ c_ϱ/Ψ₀`), so **L3 disappears**. Moreover the term `ψ(Δ′+D₀)` is now
governed by the Gevrey branch, `ψ(D₀) ≤ C_ϱ(1+D₀)D₀^{−1}e^{−(2/3)√D₀}` with
`√D₀ = (3λ/8)(1+ε₀/4)ℓ`, i.e.

```
e^{−(2/3)√D₀} = e^{−(λ/4)(1+ε₀/4) ℓ} = (qT/2π)^{−(λ/4)(1+ε₀/4)} ,
```

which is the `(qT)^{−K′}` of B.6's "Gevrey tail at distance `≥` the window
length". **This is the one place in the whole verification where the
stretched-exponential branch of `ψ` is used** — and it is used for a term that
was already negligible. So `I′` changes no step adversely; it makes `E₂`
strictly smaller. I therefore state the final bound with `I`, which is the
conservative choice.

### 4.6 `E₁` under `I′` — a genuine degradation, and the third correction

The same is **not** true of `E₁`, and this is correction **(C3)**. If the
decomposition is performed on `I′ × I′` while the lattice is kept at
`{τ_k}_{0≤k<d} ⊂ (T,2T]`, then the "missing" lattice points `τ_{−1}, τ_{−2},
…` and `τ_d, τ_{d+1}, …` with `jh < D₀` lie **inside** the integration window,
so their `∫_{I′}ψ(τ−τ_k)dτ` is not small: it is `≍ 2Ψ₀`. There are
`2⌈D₀/h⌉ = 2⌈D₀L/2π⌉ ≍ ℓ³` such indices, whence

```
Σ_{k ∉ [0,d)} ( ∫_{I′} ψ(τ−τ_k) dτ )²  ≥ c · (D₀ L) Ψ₀²   ≍ ℓ³ (log ℓ)² ,
```

against the `I`-version's `(3/π)c_ϱΨ₀L ≍ ℓ log ℓ`. That is a degradation by a
factor `≍ D₀ Ψ₀ ≍ ℓ² log ℓ`, giving `|E₁| ≪ L³ℓ² · D₀ Ψ₀² ≍ L³ ℓ⁴ (log ℓ)²`,
which **violates (T1)** (`L³ℓ²·logs`) by two full powers of `ℓ = log q`, and
(§6.3) would break (T3) for all `ε₀ ≤ 2`.

The fix is forced and is the one [SOURCE] already makes: **`E₁`'s window must
match the lattice span**, i.e. `I × I` with `τ_k ∈ I` for `0 ≤ k < d`. (If one
insists on `I′ × I′` one must extend the lattice to
`0 ≤ k < d′ := ⌊(T + 2D₀)/h⌋`, after which `E₁` is again `≪ L³ℓ²Ψ₀`.) B.6
specifies neither `I×I` nor `I′×I′` — it writes `ℝ²`, which is ill-defined
(§2.1) — so the specification as written does not pin this down, and the
naive reading `I′×I′` (suggested by "`E₂` := the `I′`-truncation error") is the
wrong one. **This is a real gap in B.6's import specification**, repairable but
not repaired there.

## 5. Interchange and convergence justifications, collected

Every interchange used above, with the majorant exhibited.

### 5.1 The per-character master majorant

For each `χ ≠ χ₀` mod `q`, by Lemma (averaged trace) `ν_χ = μ_{κ(χ)} + P_{X,χ}`
(no `Π_X`), so by Lemma F(iv)'s bound on `M(τ)` and by
`|P_{X,χ}(τ)| ≤ (1/π)Σ_{n≤X}Λ(n)/√n ≤ (3/π)√X` (which is (5.1) of Lemma 5.1,
valid for `X ≥ x₀`):

```
(P)   |ν_χ(τ)| ≤ (1/2π)( ℓ + log(2 + |τ|/T) + 5 ) + (3/π)√X
              =: B_q + (1/2π) log(2 + |τ|/T) ,      B_q := (ℓ+5)/2π + 3√X/π ,
```

for every `τ ∈ ℝ` and every `χ ≠ χ₀`. This is the exact family analogue of
(5.4), with `Π_X` deleted. `B_q` carries a power of `q`; it is used **only**
for finiteness.

Master majorant for all the double integrals below:

```
(D)   D(τ,τ′) := ( Σ_{k ∈ ℤ} ψ(τ−τ_k)ψ(τ′−τ_k) ) · β_q(τ) β_q(τ′),
      β_q(τ) := B_q + (1/2π) log(2 + |τ|/T) .
```

`D` is finite and integrable on `ℝ²`: by Tonelli (all factors `≥ 0`)

```
∬_{ℝ²} D = Σ_{k∈ℤ} ( ∫_ℝ ψ(τ−τ_k) β_q(τ) dτ )² ,
```

each inner integral is `≤ 2Ψ₀ B_q + (1/2π)∫_ℝψ(r)log(2+|τ_k+r|/T)dr < ∞`
(convergent since `ψ(r) ≤ c_ϱ/r²` and `log` grows sublinearly), and it is
uniformly bounded in `k` **only for `|τ_k| ≤ 2T`**, so the full bi-infinite sum
`Σ_{k∈ℤ}` in (D) is *not* finite. Consequently (D) is used only in the two
forms in which it is finite, namely with `Σ_{k<d}` (finitely many terms) or
with `Σ_{k∉[0,d)}` **restricted to a bounded `(τ,τ′)`-window**. This is the
analytic content of correction (C2): over `ℝ²` the `k`-sum outside `[0,d)`
gives `Σ_{k∉[0,d)}(2Ψ₀B_q)² = ∞`.

### 5.2 Interchange 1: the sum over zeros ↔ the integral in (5.6)

Claim (per character): `Σ_{k,l<d} G_{kl}² = ∬_{ℝ²} K² ν_χ ν_χ′`.

Licence: `|K(τ,τ′)| ≤ Σ_{k<d}ψ(τ−τ_k)ψ(τ′−τ_k)` (triangle inequality plus
(2.17)) and

```
∬_{ℝ²} K² |ν_χ(τ)ν_χ(τ′)| ≤ aL² ∬ |K| β_q β_q'
   ≤ L² Σ_{k<d} ( ∫_ℝ ψ(τ−τ_k)β_q(τ)dτ )²  <  ∞
```

— a **finite** sum of finite terms, using `|K| ≤ aL²` from (5.7) and (P).
Tonelli licenses pulling the finite `k`-sum out; Fubini then licenses the
identity. This is [SOURCE]'s own justification, transposed; the only change is
that `Π_X` is absent and `B` is `B_q`.

### 5.3 Interchange 2: `Σ_k` ↔ `∬` in §2.4, §2.10, §2.14

All three are interchanges of a sum of **nonnegative** terms with an integral
of a **nonnegative** integrand:

* §2.4: `∬_{I×I} (Σ_{k∉[0,d)} ψ(τ−τ_k)ψ(τ′−τ_k)) β(τ)β(τ′) =
  Σ_{k∉[0,d)} (∫_I ψ(τ−τ_k)β(τ)dτ)²` — **Tonelli**, no domination needed. The
  result is finite by §2.7 (`≤ (ℓ+log4)²[10Ψ₀² + (3/π)c_ϱΨ₀L] < ∞`), which
  *a posteriori* confirms that the corresponding signed integral
  `∬_{I×I}K_out(K+K_∞)W` converges absolutely, licensing the passage from
  `E₁` to its bound.
* §2.10: same, with `Σ_{k<d}` (finite) over `{τ∉I}×ℝ` — **Tonelli**, and
  finiteness follows from §4.1 steps (iv),(v).
* §2.14: `Σ_{k<d}∫_{τ∉I}ψ(τ−τ_k)B̄(τ)dτ = ∫_{τ∉I}B̄(τ)σ(τ)dτ` — a **finite**
  sum, so linearity of the integral suffices; each term is finite by (E) and
  (M).

### 5.4 Interchange 3: `avg_χ` ↔ the double integrals, and ↔ the `E₁/E₂` splitting

`avg_χ = (q−2)^{−1}Σ_{χ≠χ₀}` is a **finite** average. For each `χ`, §5.2 gives
`∬_{ℝ²}K²|ν_χν_χ′| < ∞`. Hence, by finite linearity of the Lebesgue integral
(no convergence theorem is required at all):

```
avg_χ ∬_{ℝ²} K² ν_χ(τ)ν_χ(τ′) dτdτ′ = ∬_{ℝ²} K(τ,τ′)² W(τ,τ′) dτ dτ′ ,
```

and likewise on each of the three sub-regions/sub-kernels `I×I` with `K_∞²`,
`I×I` with `K²−K_∞²`, `(I×I)^c` with `K²`. The splitting itself is licensed
because each of the three pieces is separately absolutely convergent: the
first two are integrals over a **bounded** region `I×I` of functions bounded by
`aL²·(aL²)·¼(ℓ+log4)²`; the third is bounded by §4.1. Therefore

```
avg_χ [ L² tr G̃_χ² ] = L² M + E₁ + E₂,   M := ∬_{I×I} Φ(τ−τ′)² W(τ,τ′) dτdτ′,
```

with `E₁, E₂` now understood as the averaged quantities. **B.6's assertion
that "the average commutes with the integrals and with the `E₁/E₂` splitting"
is verified**, with the caveat that it commutes with *[SOURCE]'s* splitting
(over `I×I` and `(I×I)^c`), not with B.6's own `ℝ²` splitting, in which the
individual pieces are infinite (§2.1). Note also that the resulting bound is a
bound on the *family average* only; individual characters may (and generically
do) have end effects of size `≍ L³ X`, which is a power of `q`.

### 5.5 Interchange 4: Cauchy–Schwarz over the family, inserted under the integral sign

`|W(τ,τ′)| = |avg_χ[ν_χ(τ)ν_χ(τ′)]| ≤ (avg_χ ν_χ(τ)²)^{1/2}(avg_χ ν_χ(τ′)²)^{1/2}
= B̄(τ)B̄(τ′)` is a **pointwise** inequality between measurable functions of
`(τ,τ′)` (Cauchy–Schwarz in `L²` of the finite probability space
`{χ ≠ χ₀}` with uniform measure), hence may be inserted inside any integral
with a nonnegative kernel. Both `(τ,τ′) ↦ W(τ,τ′)` and `(τ,τ′) ↦ B̄(τ)B̄(τ′)`
are measurable: `ν_χ` is real-analytic (B.1(a)), so `W` is continuous, and
`B̄` is a finite root of a finite sum of squares of continuous functions.

### 5.6 Region splittings

Four splittings of a region of integration are used; each is a decomposition
into disjoint measurable pieces of a domain on which the integrand is
absolutely integrable, so no justification beyond countable additivity is
required:

1. `ℝ² = (I×I) ⊔ (I×I)^c` (§2.1) — absolute integrability from §5.2.
2. `(I×I)^c ⊆ ({τ∉I}×ℝ) ∪ (ℝ×{τ′∉I})` (§2.9) — a *union*, not a partition;
   the inequality (not identity) is what is used, with the factor `2` from
   symmetry.
3. `{|τ′−τ_k| ≤ 2T} ⊔ {|τ′−τ_k| > 2T}` (§2.11–§2.12) — integrand `≥ 0`.
4. `{τ∉I, Δ ≤ 2T} ⊔ {τ∉I, Δ > 2T}` (§2.16–§2.17) — integrand `≥ 0`; and
   inside 4, the `Δ`-split at `Δ₁ = c_ϱ/Ψ₀` realising `min(Ψ₀, c_ϱ/Δ)`,
   likewise.

### 5.7 Standing hypotheses carried

`q` prime, `q ≥ q₀(ε₀)` where `q₀` is large enough that (a) `2 ≤ X < q/2`
(B.4 — with B.4's explicit warning that this genuinely depends on `ε₀`), (b)
`ℓ ≥ 51` so that (M) holds with the constant `¼`, (c) `L ≥ 8` so that `w = 1`
is admissible in (2.11), (d) `X ≥ x₀` for (5.1). No other hypothesis is used.

---

## 6. The main term and the ratio

### 6.1 (T2): "the main term is `≍ L² T ℓ`" — **this is misstated**

The main term produced by the decomposition is `L² M` with

```
M = ∬_{I×I} Φ(τ−τ′)² W(τ,τ′) dτ dτ′ .
```

The brief's own material determines the **archimedean** part of `M`. Write
`W = W_arch + W_cross + W_prime` with `W_arch(τ,τ′) := avg_χ[μ_{κ(χ)}(τ)μ_{κ(χ)}(τ′)]`.
Since `μ_κ` takes only two values as `χ` varies (B.3 Step 6), `W_arch =
p_e μ_0(τ)μ_0(τ′) + p_o μ_1(τ)μ_1(τ′)` with `p_e + p_o = 1`, and B.3 Step 6
gives `μ_κ(τ) = (1/2π)log(q|τ|/2π) + O(τ^{−2}) > 0` for `|τ| ≥ 1`, so on `I`

```
W_arch(τ,τ′) = (ℓ²/4π²)(1 + O(1/ℓ))       (τ, τ′ ∈ I).
```

Also, by (2.15), (2.18) and §5.4 of [SOURCE] (`∫_ℝΦ² = 2πbL`,
`∫_ℝ Φ(x)²|x|dx ≪ log L`),

```
∬_{I×I} Φ(τ−τ′)² dτ dτ′ = ∫_ℝ ( T − |x| )_+ Φ(x)² dx = 2π b L T + O(log L).
```

Hence

```
∬_{I×I} Φ(τ−τ′)² W_arch = ( b L T ℓ² / 2π )( 1 + O(1/ℓ) ) + O( ℓ² log L ),
```

exactly parallel to Proposition 5.5. So **the archimedean main term is
`≍ L T ℓ²`, and `L² M ≍ L³ T ℓ²`** — a factor `L ℓ ≍ λ ℓ² ≍ (log q)²` larger
than the `L² T ℓ` asserted in (T2)/B.6. I believe (T2) has confused `M` (whose
size is `≍ 2πbL∫_I W ≈ 2πbL·T·(ℓ/2π)²`) with `∫_I ν ≍ N(T,2T) ≍ Tℓ/2π`; but
the brief does not contain the family analogue of (5.8)/Proposition 5.5, so:

**Quantity not determined by this brief (ground rule 8):** the sizes of
`∬_{I×I}Φ²W_cross` and `∬_{I×I}Φ²W_prime`, i.e. the family analogues of
`2M[μ,P_X]` and `M[P_X,P_X]`. Establishing that they do not cancel the
archimedean term requires the family analogue of §5.4/§5.5 of [SOURCE], which
is not quoted. I therefore carry the main term symbolically as

```
L² M = c_M · L³ T ℓ² ,    c_M = (b/2π)(1 + o(1)) + (contribution of W_cross, W_prime),
```

and verify (T3) **twice**: once with (T2) as *asserted* (`L²Tℓ`, the
conservative reading, which requires no unproved input), and once with the
value the brief's own Proposition 5.5 gives (`c_M L³Tℓ²` with `c_M ≍ 1`).
Since the asserted (T2) *understates* the main term by `≍ ℓ²`, verifying (T3)
against it is strictly harder, and it is the verification I present as
decisive.

### 6.2 (T1): confirmed, with the placeholder eliminated

Adding (E₁-final) and (E₂-final):

```
|E₁| + |E₂| ≤ (3c_ϱ/2π) L³ℓ²Ψ₀ (1+o(1)) + (c_ϱ/π) L³ℓ²Ψ₀(1 + log T + log Ψ₀)(1+o(1))
            ≤ (c_ϱ/π) L³ ℓ² Ψ₀ ( 5/2 + log T + log Ψ₀ ) (1 + o(1)) .
```

Substituting the explicit values `Ψ₀ ≤ 2 log L + 9`, `log T = (2+ε₀)log log q`,
`log Ψ₀ ≤ log log log q + O(1)`, `log L ≤ log ℓ = log log q + o(1)`,
`c_ϱ ≤ 31.3`:

```
|E₁| + |E₂| ≤ (2c_ϱ/π)(2+ε₀) · L³ ℓ² (log L)(log ℓ) (1 + o(1))
            ≤ 20 (2+ε₀) · L³ ℓ² (log ℓ)²          (q ≥ q₀(ε₀)) .
```

**(T1) is confirmed**, and the placeholder "`(log-factors)`" is now
`Ψ₀·(5/2 + log T + log Ψ₀)`, i.e. `L1 · (L2 + L3 + O(1))` in the table of
§4.2 — three named factors, of orders `log log q`, `log log q`,
`log log log q`, and no others.

### 6.3 (T3): the ratio, for every fixed `ε₀ > 0`

**Reading A — against (T2) as asserted, `L²Tℓ`** (the conservative one):

```
(|E₁|+|E₂|) / (L²Tℓ)  ≤  20(2+ε₀) · L ℓ (log ℓ)² / T
                       =  20(2+ε₀) λ · ℓ² (log ℓ)² / T
                       =  20(2+ε₀) λ · (log q)²(1+o(1)) · (log log q)²(1+o(1)) / (log q)^{2+ε₀}
                       =  20(2+ε₀) · (log log q)² (log q)^{−ε₀} (1 + o(1)) .
```

This is `o(1)` **for every fixed `ε₀ > 0`**, because `(log log q)^2 =
(log q)^{o(1)}`. Written in the language of requirement 1.1.3: **the ratio is
of the form `ℓ² (log ℓ)^c / T` with `c = 2` exactly — not of the form
`ℓ^{2+δ}/T` with `δ > 0`.** The exponent of `ℓ` is exactly `β = 2`; the only
excess over `ℓ²/T` is the factor `(log ℓ)² = (log log q)²`, which is
`o((log q)^{ε₀})` for every `ε₀ > 0`. **No positive power of `log q` survives:
the ratio is `(log q)^{−ε₀}` times `20(2+ε₀)(log log q)²(1+o(1))`.**

Explicitly, for any fixed `ε₀ > 0` the ratio is `≤ (log q)^{−ε₀/2}` once
`(log log q)² ≤ (log q)^{ε₀/2}/(20(2+ε₀))`, i.e. for all `q ≥ q₁(ε₀)`.

The claim in (T3) that the ratio is "`≍ Lℓ/T ≍ ℓ²/T = (log q)^{−ε₀}`" is
therefore correct *up to the two factors `log L` and `log T`*, which (T3)'s
"`(log-factors)`" had suppressed; naming them changes `(log q)^{−ε₀}` into
`(2+ε₀)(log log q)²(log q)^{−ε₀}`, still `o(1)` for every `ε₀ > 0`.

**Reading B — against the main term the brief's Proposition 5.5 gives,
`c_M L³Tℓ²`:**

```
(|E₁|+|E₂|) / (c_M L³ T ℓ²)  ≤  (20(2+ε₀)/c_M) (log ℓ)² / T
   = (20(2+ε₀)/c_M) (log log q)² (log q)^{−2−ε₀} (1+o(1)) → 0 ,
```

`o(1)` for every `ε₀ > 0` and indeed even for `ε₀ = 0`. Reading B is far more
comfortable; Reading A is the one I certify, since it needs no input beyond
this brief.

### 6.4 The two counterfactuals, for the record

* **If B.6(a)'s literal envelope `ψ_B` is used** (no `min` with (2.17)), then
  `Ψ₀ ≍ L`, so §2.7 gives `Σ ≍ L² ` instead of `≍ L log L`, `F₂ ≍ Lℓ` instead
  of `Ψ₀ℓ`, and `|E₁|+|E₂| ≍ L⁴ℓ²·(log T)`. Reading A's ratio becomes
  `≍ L²ℓ(log T)/T ≍ (log q)^{1−ε₀}(log log q)`, which **fails to be `o(1)` for
  every `ε₀ ≤ 1`**. So (C1) is not cosmetic.
* **If `E₁` is taken over `I′×I′` with the lattice unchanged** (§4.6), then
  `|E₁| ≍ L³ℓ⁴(log ℓ)²` and Reading A's ratio is
  `≍ ℓ⁴(log ℓ)²/T ≍ (log q)^{2−ε₀}(log log q)²`, which **fails for every
  `ε₀ ≤ 2`**. So (C3) is not cosmetic either.

Both counterfactuals are consistent with Reading B remaining `o(1)`, which is
one more reason the (T2) misstatement matters: under the correct (larger) main
term the accounting is robust to both errors, but the accounting **as B.6
states it** is not.

## 7. VERDICT

## VERDICT: CLOSES — with three explicitly stated corrections to [ARTICLE]'s B.6, none of which is fatal

Lemma 5.4's proof **does** survive the replacement of its constant pointwise
hypothesis `|ν(τ)ν(τ′)| ≤ B²`, `B = l + 4√X`, by the function-valued majorant
`|W(τ,τ′)| ≤ B̄(τ)B̄(τ′)`, `B̄(τ) ≪ ℓ + log(2+|τ|/T)`. Every displayed
inequality of the proof survives, four of them in modified form (§2.3, §2.4,
§2.11–§2.13, §2.16–§2.18), none of them fails. The two envelope integrals
against the growing weight — §2.12 (`∫_{2T}^∞ ψ(r)(ℓ+log(4r/T))dr`) and
§2.17 (its `σ`-analogue) — **converge, and with the claimed size**: each is
`≪ c_ϱ ℓ/T` and each is *smaller* than the corresponding bounded-range term by
a factor `≍ c_ϱ/(Ψ₀T)`. They are absorbed by the `c_ϱ/r²` branch of the
envelope alone; the stretched-exponential branch is not needed for them (it is
needed only for the `D₀`-margin term of §4.5). This settles the item B.5
calls "the single genuinely open item in (R2)", in the affirmative.

### Final display (requirement 1.1.5)

For `q` prime, `q ≥ q₀(ε₀)`, with `ℓ = log(qT/2π)`, `T = (log q)^{2+ε₀}`,
`λ = 1 − 1/log log q`, `L = λℓ`, `w = 1`, `c_ϱ = 4‖ϱ_B′‖_∞ + 4‖ϱ_B″‖₁ ≤ 31.3`,
`Ψ₀ = 4 + 2log(c_ϱL/4) ≤ 2 log L + 9`, and `E₁, E₂` the averaged end effects
of §2.1 taken over `I × I` and `(I × I)^c` respectively:

```
        |E₁| + |E₂|  ≤  (c_ϱ/π) · L³ ℓ² · Ψ₀ · ( 5/2 + log T + log Ψ₀ ) · (1 + o(1))

                     ≤  20 (2 + ε₀) · L^{3} ℓ^{2} (log L)^{1} (log ℓ)^{1}

        i.e.   α = 3,  β = 2,  γ = 1,  δ = 1,  C = 20(2+ε₀),

        with the three logarithms named:
            log L  ←  Ψ₀ = ∫₀^∞ψ            (E₁ §2.7; E₂ §2.11, §2.15–2.16)
            log T  ←  ∫_{c_ϱ/Ψ₀}^{2T} c_ϱ dΔ/Δ   (E₂ §2.16),   log T = (2+ε₀) log log q
            log Ψ₀ ←  the split point Δ₁ = c_ϱ/Ψ₀  (E₂ §2.16),  ≤ log log log q + O(1)
        and no others.
```

Ratio against the main term as (T2) asserts it (`L²Tℓ`):

```
   (|E₁|+|E₂|) / (L² T ℓ)  ≤  20(2+ε₀) λ · ℓ² (log ℓ)² / T
                            =  20(2+ε₀) · (log log q)² · (log q)^{−ε₀} · (1 + o(1))
                            =  o(1)     for every fixed ε₀ > 0.
```

The ratio is of the form `ℓ²(log ℓ)^c/T` with **`c = 2`**, not `ℓ^{2+δ}/T` with
`δ > 0`; the exponent of `ℓ` is exactly `2`; **no positive power of `log q`
survives** — the surviving power is `(log q)^{−ε₀}`, times `(log log q)²`.
Against the larger main term that the brief's Proposition 5.5 actually
supplies (`≍ L³Tℓ²`) the ratio is `≍ (log log q)²(log q)^{−2−ε₀}`.

### The three corrections

**(C1) The envelope.** B.6(a)'s literal `ψ` has `∫_0^∞ψ ≍ L`, not `≪ log L`,
because its flat branch runs to `|r| ≤ 1` rather than `|r| ≤ 2/L`. Using it
costs a factor `L/log L ≍ log q/log log q` in **both** `E₁` and `E₂` and breaks
(T3) for every `ε₀ ≤ 1` under (T2) as asserted. **Repair:** take
`ψ := min{L, 2/|r|, c_ϱ/(wr²), C_ϱ(1+w|r|)|r|^{−1}e^{−(2/3)√(w|r|)}}`, which is
legitimate because [ARTICLE]'s Gevrey window is a legal `ϱ` in [SOURCE] §2.2,
so (2.13)/(2.17)/(2.18) apply to it verbatim, with `c_ϱ ≤ 31.3` computed
explicitly in §1.2. With this `ψ`, `Ψ₀ ≤ 2 log L + 9` and the claimed
accounting holds.

**(C2) The region for `E₁`.** B.6's display `E₁ := ∬_{ℝ²}(K_d²−K_∞²)νν′` is
`∞ − ∞`: `∬_{ℝ²}K_∞²W = L²∬_{ℝ²}Φ(τ−τ′)²W = +∞` because the archimedean part
of `W` grows without bound along the diagonal while `∫Φ² = 2πbL > 0`.
**Repair:** use [SOURCE]'s split, `E₁` over `I×I`, `E₂` over `(I×I)^c`. The
"kernel corrected" parenthesis in B.6 fixes a different (real) error and does
not address this one.

**(C3) `I` versus `I′` for `E₁`.** If `E₁` is taken over `I′×I′` with the
lattice unchanged, `≍ D₀/h ≍ ℓ³` of the omitted lattice points sit inside the
integration window, and `|E₁|` degrades from `≍ L³ℓ²Ψ₀` to `≍ L³ℓ⁴(log ℓ)²`,
breaking (T3) for every `ε₀ ≤ 2` under (T2) as asserted. **Repair:** `E₁`'s
window must match the lattice span (`I×I`), or the lattice must be extended to
`d′ = ⌊(T+2D₀)/h⌋`. `E₂`, by contrast, only improves under `I′` (§4.5), where
`log T` is replaced by `ε₀ log log q + O(1)` and `log Ψ₀` disappears.

### And one correction to the target claims themselves

**(T2) as stated is wrong**, and wrong in the safe direction. The main term
against which `E₁+E₂` is measured is `L² M ≍ L³ T ℓ²` (archimedean part
computed in §6.1 from Proposition 5.5 and B.3 Step 6), not `L² T ℓ`; the
asserted value understates it by `≍ Lℓ ≍ λℓ² ≍ (log q)²`. Since it understates,
(T3) holds a fortiori, and I certified (T3) against the *understated* value.
I flag (per ground rule 8) that the sizes of the cross and prime parts of `M`
are **not determined by this brief** — the family analogue of (5.8) /
Proposition 5.5 is not quoted — so the value `L³Tℓ²` is established here only
for the archimedean part of `M`.

### Summary of what survives, unchanged / modified / fails

| display in §4.5 | status |
| --- | --- |
| `tr G̃² = M + O(Ll log l(l²+X))` | modified: `X` deleted, `l ⟶ log T` |
| split `∬K_∞² + E₁ + E₂` | survives (with (C2): region `I×I`, not `ℝ²`) |
| `|K²−K_∞²| ≤ 2aL²|K_out|` | unchanged |
| `|ν|,|ν′| ≤ B` on `I` | modified: `B̄ ≤ 0.478ℓ` on `I` |
| `|E₁| ≤ 2L²B²Σ(∫_Iψ)²` | modified: `B² ⟶ ¼(ℓ+log4)²` |
| lattice geometry `dist(τ_k,I)=jh` | unchanged |
| `∫_Δ^∞ψ ≤ min(Ψ₀,c_ϱ/Δ)` | unchanged (with (C1)'s `ψ`) |
| `Σ ≤ 10Ψ₀²+6c_ϱΨ₀/h ≪ L log L` | unchanged (with (C1)'s `ψ`) |
| `|E₁| ≪ L³B² log L` | modified: `≪ c_ϱ L³ℓ²Ψ₀` |
| `|E₂| ≤ 2∫_{τ∉I}∫_ℝ K²|νν′|` | modified: `|νν′| ⟶ B̄B̄′` |
| product display for `E₂` | modified: `|ν_X| ⟶ B̄` |
| second factor, `|τ′−τ_k| ≤ 2T` | modified: `2Ψ₀B ⟶ Ψ₀(ℓ+log6)` |
| second factor, `r > 2T`, `≪ B/T` | modified: `≪ c_ϱℓ/T`; **converges** |
| second factor `≤ 3Ψ₀B` | modified: `≤ 2Ψ₀ℓ` |
| `Σ_k` first factor `= ∫_{τ∉I}|ν|σ` | modified: `|ν| ⟶ B̄` |
| `σ ≤ ψ(Δ)+(L/2π)min(Ψ₀,c_ϱ/Δ)`, `σ ≤ dc_ϱ/Δ²` | unchanged |
| `Δ ≤ 2T`: `≤ 2B(Ψ₀+c_ϱL log T)` | modified: `B ⟶ ½(ℓ+log6)`; source of `log T` |
| `Δ > 2T`: `≪ c_ϱLB` | modified: `≪ c_ϱLℓ`; **converges** |
| `∫_{τ∉I}|ν|σ ≪ BLl` | modified: `≪ c_ϱLℓ(1+log T+log Ψ₀)` — **`l` here is `log T`, not `ℓ`** |
| `|E₂| ≪ L³B²l log L` | modified: `≪ c_ϱL³ℓ²Ψ₀(1+log T+logΨ₀)` |
| divide by `L²`, `B² ≪ l²+X` | modified: `B² ⟶ ¼ℓ²`, `X` deleted |

No display **fails**.

---

## 8. Confidence

**Self-assessed confidence: 72%.**

Scale: this is my probability that a careful referee, given the same two
documents in full, would agree with the verdict `CLOSES` *and* with the final
display's exponents `α=3, β=2, γ=1, δ=1` and with the identification of the
three named logarithms. I am considerably more confident (≈ 92%) in the weaker
claim that the substitution `B² ⟶ B̄(τ)B̄(τ′)` does not break Lemma 5.4 — i.e.
that the answer to B.5's "single genuinely open item" is yes — and
considerably less confident (≈ 45%) that (T2) is genuinely misstated rather
than referring to a normalisation of `tr Ĝ²` that the brief does not display.

**What would move it:** sight of the family analogue of [SOURCE] §5.4–§5.5
(the evaluation of `M` for `avg_χ`, i.e. the analogue of (5.8) and Proposition
5.5) would settle §6.1 and move confidence to ≈ 88% or, if the cross/prime
terms behave differently from what I assumed, expose the one place where I
could not check the arithmetic.

---

## 9. Three weakest steps in my own argument

1. **§6.1, the size of the main term.** I established only the *archimedean*
   part of `M`, because the brief does not quote the family analogue of (5.8)
   or Proposition 5.5; I assumed the cross term `2M[μ_κ, P_{X,χ}]` and the
   prime term `M[P_{X,χ}, P_{X,χ}]`, averaged over `χ`, do not cancel the
   `bLTℓ²/2π` I computed, and if they did (they are not sign-definite off the
   diagonal) my Reading B would be void — though Reading A, which I certified,
   does not depend on this.

2. **§1.2 (C1), the claim that (2.13)/(2.17)/(2.18) transfer verbatim to
   [ARTICLE]'s Gevrey window.** I argued this from "`ϱ_B` is `C^∞`,
   nondecreasing, `0` on `(−∞,0]`, `1` on `[1,∞)`, hence a legal `ϱ`", and I
   computed `‖ϱ_B″‖₁ = 2‖ϱ_B′‖_∞` from the unimodality of `ϱ_B′` — but I have
   not seen [ARTICLE]'s actual definition of `φ` in terms of `ϱ_B` (the brief
   says "Gevrey flat-top with the integral-of-bump ramp" without displaying the
   formula (2.12)-analogue), so if [ARTICLE] normalises the ramp differently
   (e.g. ramp width proportional to `L`, permitted by (2.11)) then `Ψ₀ =
   4 + 2log(c_ϱL/4w)` changes and, with `w ≍ L`, `Ψ₀ = O(1)` — better, but the
   `c_ϱ/(wΔ)` bounds in §2.16 change by `1/w`, which I have not re-audited.

3. **§4.6 (C3), the `I′` degradation.** My lower bound
   `Σ_{k∉[0,d)}(∫_{I′}ψ(τ−τ_k))² ≳ (D₀L)Ψ₀²` treats `∫_{I′}ψ(τ−τ_k)dτ ≍ 2Ψ₀`
   for the `≍ D₀/h` lattice points lying within `D₀` of the window edge, which
   is right for the *majorant* but is not a lower bound for `|E₁|` itself —
   `K_out` could conceivably enjoy cancellation there that the envelope
   destroys. So (C3) is rigorous as a statement that *this method* fails on
   `I′×I′`, not as a statement that `E₁` is genuinely that large; and I did
   not have B.6's own choice of region to check against, since it writes `ℝ²`.

