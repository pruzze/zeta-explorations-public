# Experiment 5.4 — Solver B (Fable): the Lemma 5.4 majorant matching

Task: run [SOURCE] Lemma 5.4's proof with the constant pointwise hypothesis
`|ν(τ)ν(τ′)| ≤ B²`, `B = l + 4√X`, replaced by the family-averaged
function-valued majorant `|W(τ,τ′)| ≤ B̄(τ)B̄(τ′)`,
`B̄(τ) ≪ ℓ + log(2 + |τ|/T)` (Lemma F(iv)), and decide whether the claimed
bookkeeping (T1)–(T3) of [ARTICLE] B.6/(R2) holds. Everything below is
derived from the brief alone.

Executive summary of the outcome (full derivation follows):

* The substitution **closes**, with the final bound
  `|E₁| + |E₂| ≤ C c_B (2+ε₀) L³ ℓ² (log ℓ)²` (all factors named below).
* Four corrections to [ARTICLE]'s own accounting are required, none fatal:
  (C-a) B.6's display defining `E₁` over `ℝ²` is literally divergent and must
  be read as [SOURCE]'s `I×I` split; (C-b) B.6(a)'s literal envelope
  (`ψ = ‖φ‖₁` on `|r| ≤ 1`) has `Ψ₀ ≍ L`, not `≍ log L`, and would degrade
  the bound to `L⁴ℓ²`— the `2/|r|` branch of (2.17) must be intersected in,
  which is free; (C-c) B.6's claim that the lattice-tail piece is
  `≪ ℓ²L(qT)^{−K′}` is wrong (the outside lattice points sit at distance
  `h = 2π/L`, not `L`, from `I`; the true size is `≍ L³ℓ² log L`), but this
  is *below* the claimed collected bound, so (T1) survives; (C-d) the ratio
  computation in (T3) mixes the `L² tr G̃²` scale (for the error) with the
  `tr G̃²` scale (for the main term); on matched scales the ratio is
  `≍ (log ℓ)²/T`, a factor `Lℓ` *smaller* than the claimed `Lℓ/T`, so the
  `o(1)` conclusion holds a fortiori, for every fixed `ε₀ > 0`.
* One genuine gap *outside the scope of Lemma 5.4* is flagged under ground
  rule 8: the brief's material proves the main term's archimedean part is
  `≍ L²Tℓ` and the whole main term is `≪ L²Tℓ`, but the *lower* bound for
  the full main term (no cancellation from the prime part) is [SOURCE]
  §5.4 / (R1) material not quoted in the brief; (T3) is verified relative to
  the main-term size that (T2) asserts.

---

## 1. Setup and conventions

### 1.1 Objects and parameters (family setting, §3.3 / §6 of the brief)

```
q prime, q → ∞;  ε₀ > 0 fixed;  T := (log q)^{2+ε₀};
ℓ := log(qT/2π) = (1 + o(1)) log q;
λ = λ(q) := 1 − 1/log log q;   L := λℓ;   X := e^L;
I := (T, 2T];   I′ := (T − D₀, 2T + D₀],  D₀ ≍ ℓ²;
h := 2π/L;   d := ⌊LT/2π⌋ = ⌊T/h⌋;   τ_k := T + kh (k ∈ ℤ);
K(τ,τ′) := Σ_{0≤k<d} φ̂(τ−τ_k) φ̂(τ′−τ_k);   K_∞ := Σ_{k∈ℤ} (…) = L Φ(τ−τ′);
K_out := K_∞ − K;
W(τ,τ′) := avg_χ [ν_χ(τ) ν_χ(τ′)],   avg_χ := (q−2)^{−1} Σ_{χ≠χ₀};
M̄ := ∬_{I×I} Φ(τ−τ′)² W(τ,τ′) dτ dτ′.
```

Size relations used throughout, each immediate from the definitions:

```
(S1)  ℓ = log q + (2+ε₀) log log q − log 2π = (1+o(1)) log q;
(S2)  ℓ/L = 1/λ = 1 + O(1/log log q) → 1, hence  L ≍ ℓ  and
      L^a ℓ^b ≍ ℓ^{a+b}  for fixed a, b;
(S3)  log L = log ℓ + log λ = log ℓ + O(1/log log q);
(S4)  log ℓ = log log q + o(1);
(S5)  log T = (2+ε₀) log log q = (2+ε₀)(log ℓ)(1 + o(1));
(S6)  T = (log q)^{2+ε₀} = (1+o(1))^{2+ε₀} ℓ^{2+ε₀},  so  ℓ²/T = (1+o(1)) (log q)^{−ε₀};
(S7)  d h ≤ T < (d+1) h,  so  τ_d ≤ 2T < τ_{d+1};  d = ⌊LT/2π⌋ ≍ ℓ^{3+ε₀+o(1)}.
```

### 1.2 Symbolic constants carried (ground rule 8)

* `c_B := 4‖ϱ_B′‖_∞ + 4‖ϱ_B″‖₁` — [SOURCE]'s envelope constant `c_ϱ` of
  (2.13) evaluated at [ARTICLE]'s profile `ϱ = ϱ_B`. It is finite (see
  §1.3) and `≥ 4`, but its numerical value is **not determined by the
  brief**; it is carried symbolically. It is an absolute constant
  (independent of `q, T, ε₀`). Everywhere below, `c_B` is [SOURCE]'s
  (2.13)-constant, **never** [ARTICLE]'s stretched-exponential exponent
  `c_ϱ = 2/3` (collision noted in brief §3.1).
* `x₀` — the threshold in (5.1) for `Σ_{n≤x} Λ(n)/√n ≤ 3√x`; since
  `X = e^L → ∞`, `X ≥ x₀` for `q ≥ q₀`.
* `q₀(ε₀)` — a threshold below which nothing is claimed; it absorbs
  [SOURCE]'s `T ≥ T₀`, the `X < q/2` criterion of B.4, and all `1+o(1)`
  factors that I make explicit.
* `C, C′, C₁, …` — absolute positive constants, re-derived where they matter.

### 1.3 The envelope: which `ψ`, and why (correction (C-b))

[ARTICLE]'s window is [SOURCE]'s taper (2.12) with profile `ϱ = ϱ_B` and
ramp width `w = 1`. Two facts:

1. `ϱ_B` **is an admissible [SOURCE] profile.** `ϱ_B(x) =
   I_b^{−1}∫₀^x h(t)h(1−t)dt` with `h(t) = e^{−1/t}1_{t>0}` is `C^∞`
   (the integrand `h(t)h(1−t)` is smooth and compactly supported in
   `[0,1]`), nondecreasing, `= 0` on `(−∞,0]`, `= 1` on `[1,∞)`
   (normalization by `I_b`). In particular `ϱ_B ∈ C³(ℝ)` with
   `‖ϱ_B′‖_∞, ‖ϱ_B″‖₁ < ∞`, so `c_B < ∞`. Also `w = 1 ≤ L/8` for
   `q ≥ q₀`, so (2.11) holds. **Hence (2.12)–(2.18) of [SOURCE] apply
   verbatim to [ARTICLE]'s window with `c_ϱ = c_B`.** In particular the
   three-branch envelope and its integrals:

   ```
   (E-env)  max(|φ̂(r)|, |Φ(r)|) ≤ ψ(r) := min(L, 2/|r|, c_B/(w r²)),  w = 1,
   (E-mass) Ψ₀ := ∫₀^∞ ψ = 4 + 2 log(c_B L/4)  ≤ C log L.
   ```

   The `2/|r|` branch comes from `‖φ′‖₁ = 2`, which holds for *any* taper
   (2.12) with monotone profile: `φ′` has total variation `2` because `φ`
   rises monotonically from 0 to 1 and falls back. This is [SOURCE]'s (2.13)
   and needs nothing beyond monotonicity of `ϱ_B`.

2. **B.6(a)'s literal envelope is not good enough and must be intersected
   with (E-env).** B.6(a) proposes `ψ(r) = ‖φ‖₁` for `|r| ≤ 1` and the
   Gevrey branch for `|r| > 1`. Since `‖φ‖₁ ≥ L − 2w = L − 2`, that
   envelope has `Ψ₀ ≥ ∫₀^1 ‖φ‖₁ dr ≥ L − 2`, i.e. `Ψ₀ ≍ L`, **not**
   `≍ log L`. Feeding `Ψ₀ ≍ L` into Lemma 5.4's `E₁` computation (line P6
   below) gives `10Ψ₀² + 6c_BΨ₀/h ≍ L²` instead of `≪ L log L`, hence
   `|E₁| ≪ L⁴ℓ²` instead of `L³ℓ² log L`; measured as [ARTICLE] measures
   ((T3), mixed scale, against `L²Tℓ`) that is `L²ℓ/T ≍ ℓ³/T =
   (log q)^{1−ε₀+o(1)}`, which **fails for every `ε₀ ≤ 1`**. The repair is
   free: `|φ̂(r)| ≤ 2/|r|` (one integration by parts, `‖φ′‖₁ = 2`) holds
   for this window, so the corrected envelope
   `ψ(r) := min(L, 2/|r|, c_B/r², Gevrey)` is valid, and everything below
   uses (E-env)/(E-mass). The Gevrey branch
   `C_ϱ(1+r)|r|^{−1}e^{−(2/3)√r}` (with [ARTICLE]'s `C_ϱ ≤ 2.6·10⁴`) is
   only invoked in §6.3 (the `I′` remark), where it strengthens a tail; no
   step of the main derivation needs it.

Consequences of (E-env) used repeatedly (these are [SOURCE]'s own, now
re-justified for this window):

```
(E-tail)  ∫_Δ^∞ ψ(r) dr ≤ min(Ψ₀, c_B/Δ)      (Δ > 0),
(E-min)   ψ(r) ≤ c_B/r²  and  ψ(r) ≤ L         (all r).
```

(`∫_Δ^∞ ψ ≤ ∫_Δ^∞ c_B r^{−2} = c_B/Δ`, and trivially `≤ Ψ₀`.)

### 1.4 The majorant `B̄` and the per-character crude bound

From Lemma F(iv) (verbatim in the brief):

```
(F-glob)  B̄(τ) ≤ (1/2π)(ℓ + log(2 + |τ|/T)) + L/π + O(1)   (all τ ∈ ℝ),
```

and `L/π ≤ ℓ/π`, so for `q ≥ q₀(ε₀)` (absorbing the `O(1)` into the `ℓ`
term, `ℓ → ∞`):

```
(F1)  B̄(τ) ≤ (1/2)(ℓ + log(2 + |τ|/T))          for all τ ∈ ℝ;
(F2)  B̄(τ) ≤ (1/2)(ℓ + log 6) ≤ 0.51 ℓ          for |τ| ≤ 4T;
(F3)  B̄(τ) ≤ 0.478 ℓ                             for |τ| ≤ 2T  (Lemma F's own
                                                   constant; used on I).
```

(The constant `1/2` in (F1) is generous: `3/2π = 0.4775 < 1/2` and the
`O(1)` is `o(ℓ)`; nothing below is sensitive to it beyond an absolute
constant.) `B̄` contains **no** `√X`: this is the entire point of the
substitution.

For interchange justifications only (§5), the per-character analogue of
[SOURCE]'s (5.4): from `ν_χ = μ_{κ(χ)} + P_{X,χ}`, `|μ_κ(τ)| ≤ M(τ) ≤
(1/2π)(log(q(2+|τ|)/2π) + 5)` (Lemma F(iv)), and
`|P_{X,χ}(τ)| ≤ (1/π)Σ_{n≤X}Λ(n)/√n ≤ (3/π)√X` (by (5.1), `X ≥ x₀`):

```
(5.4-fam)  |ν_χ(τ)| ≤ B_χ(τ) := (1/2π) log(q(2+|τ|)/2π) + 1 + √X
           ≤ ℓ + 4√X + log⁺(|τ|/T)        (all τ, all χ ≠ χ₀, q ≥ q₀).
```

`B_χ` grows only logarithmically in `|τ|` and is integrable against
`ψ(τ − τ_k)` (by (E-min), `∫ r^{−2} log r < ∞`). The `√X = (qT)^{λ/2}`
inside `B_χ` appears **only** in convergence licenses (§5), never in an
estimate; this realizes B.6's "no step uses a per-character pointwise
bound" for the *sizes* while still having a pointwise license for Fubini.

### 1.5 The decomposition being analyzed

Per character, [SOURCE] (5.6) (imported, as [ARTICLE] does):
`L² tr G̃_χ² = ∬_{ℝ²} K(τ,τ′)² ν_χ(τ) ν_χ(τ′) dτ dτ′`, absolutely
convergent (license (J1), §5). Averaging (license (J2)):

```
(D)   L² avg_χ tr G̃_χ² = ∬_{ℝ²} K² W = ∬_{I×I} K_∞² W + E₁ + E₂,
      E₁ := ∬_{I×I} (K² − K_∞²) W,      E₂ := ∬_{(I×I)^c} K² W,
      ∬_{I×I} K_∞² W = L² M̄            (K_∞ = LΦ(τ−τ′), Lemma 2.2).
```

This is [SOURCE]'s split, region `I×I` for `E₁`. It is **not** B.6's
`ℝ²`-display; §6.2 proves the latter is divergent as written (correction
(C-a)) and that (D) is the only correct reading. All splittings in (D) are
licensed by (J1)–(J3) in §5.

---

## 2. Line-by-line pass through Lemma 5.4's proof

The proof of Lemma 5.4 (§4.5 of the brief) is broken into its displayed or
asserted steps P0–P17, in the order written. For each: **status** =
UNCHANGED (kernel-only or geometry-only, no `ν` involved), MODIFIED (give
the modified form), or FAILS (none do, under the corrected envelope).

**P0** (*splitting*). "Write the right-hand side of (5.6) as
`∬_{I×I} K_∞² νν′ + E₁ + E₂` … note `∬_{I×I} K_∞² νν′ = L²M`."
**MODIFIED**: run on `W` in place of `ν(τ)ν(τ′)`, giving (D) of §1.5 with
`M → M̄`. The splitting of `ℝ²` into `I×I` and `(I×I)^c`, and the
insertion of `K_∞²` on `I×I`, are licensed by (J1)–(J3) (§5): each of the
three integrals converges absolutely per character, so the identities hold
per character and average by linearity. The identity
`∬_{I×I}K_∞²W = L²M̄` is Lemma 2.2 (`K_∞ = LΦ(τ−τ′)`), kernel-only.

**P1** (*E₁, kernel factorization*).
`|K² − K_∞²| = |K_out||K + K_∞| ≤ 2aL²|K_out|`.
**UNCHANGED** — uses only (5.7) (`|K| ≤ aL²`, `|K_∞| ≤ aL²`) and
`K_∞ − K = K_out`; no `ν`. Valid for [ARTICLE]'s window by §1.3.1.

**P2** (*E₁, density bound on I*). "`|ν|, |ν′| ≤ B` on `I` by (5.4)."
**MODIFIED**: `|W(τ,τ′)| ≤ B̄(τ)B̄(τ′) ≤ B̄_I²` on `I×I`, where
`B̄_I := sup_{τ∈I} B̄(τ) ≤ 0.478 ℓ` by (F3). Key structural point: because
`E₁`'s region is the *bounded* set `I×I`, the non-uniformity of `B̄` on
`ℝ²` never enters `E₁` at all — the substituted majorant is again a
constant on the relevant region, with `B² = (ℓ + 4√X)² ` replaced by
`B̄_I² ≤ 0.229 ℓ²`. No growing weight, no `√X`.

**P3** (*E₁, reduction to lattice sums*).
`|E₁| ≤ 2L²B̄_I² Σ_{k∉[0,d)} (∫_I ψ(τ−τ_k) dτ)²`.
**MODIFIED** only by `B² → B̄_I²`. Derivation identical: on `I×I`,
`|K²−K_∞²||W| ≤ 2aL²B̄_I² Σ_{k∉[0,d)} ψ(τ−τ_k)ψ(τ′−τ_k)` (P1, P2, (5.7)'s
`|K_out| ≤ Σ_{k∉[0,d)}ψψ′`), then integrate over `I×I` and interchange the
`k`-sum with the integral — licensed by (J4) (§5); the double integral of
each summand factorizes as `(∫_I ψ(τ−τ_k)dτ)²`, and `a ≤ 1` gives the
stated constant.

**P4** (*lattice geometry*). "For `k = −j` (`j ≥ 1`), `dist(τ_k, I) = jh`;
for `k = d+1+j` (`j ≥ 0`), `τ_k ≥ 2T + jh` because `T + (d+1)h > 2T`."
**UNCHANGED** — pure geometry of `τ_k = T + kh`, `d = ⌊T/h⌋` (S7); the
family lattice has exactly [SOURCE]'s structure (`h = 2π/L`, `d = ⌊LT/2π⌋`).
(`I = (T,2T]` half-open vs closed is a measure-zero difference,
irrelevant to all integrals.)

**P5** (*envelope tail*). "`∫_Δ^∞ ψ ≤ min(Ψ₀, c_ϱ/(wΔ)) ≤ min(Ψ₀, c_ϱ/Δ)`."
**UNCHANGED**, with `c_ϱ = c_B`, `w = 1` — this is (E-tail), valid for the
corrected envelope of §1.3. (Under B.6(a)'s literal envelope the *form*
survives but `Ψ₀ ≍ L`; see (C-b). All subsequent uses take (E-mass),
`Ψ₀ = 4 + 2log(c_B L/4) ≤ C log L`.)

**P6** (*E₁, the lattice-tail sum*).
`Σ_{k∉[0,d)} (∫_I ψ(τ−τ_k)dτ)² ≤ 2(2Ψ₀)² + 2Σ_{j≥1} min(Ψ₀, c_B/(jh))²
≤ 10Ψ₀² + 6c_BΨ₀/h ≪ L log L`.
**UNCHANGED** as an inequality between kernel quantities (no `ν`);
re-verified in §3 step (E₁-3) with explicit constants: the sum is
`≤ 8Ψ₀² + 4c_BΨ₀/h ≤ 10Ψ₀² + 6c_BΨ₀/h`. **Named logarithm**: the factor
`log L` here is exactly `Ψ₀ = 4 + 2log(c_B L/4)` (envelope mass, (2.18)),
produced by splitting the `j`-sum at `j = c_B/(hΨ₀)`; and `1/h = L/2π`
supplies the factor `L`.

**P7** (*E₁ conclusion*). "`|E₁| ≪ L³B² log L`."
**MODIFIED**: `|E₁| ≪ L³ B̄_I² Ψ₀ ≤ C c_B L³ ℓ² log L`. Full form with
constants in §3, display (E₁-final). Status: survives with
`B² → B̄_I² ≤ 0.229ℓ²`; the log factor is `Ψ₀`.

**P8** (*E₂, symmetry*). "`|E₂| ≤ 2∫_{τ∉I}∫_{τ′∈ℝ} K²|νν′|`."
**MODIFIED** to `|E₂| ≤ 2∬_{τ∉I, τ′∈ℝ} K² B̄(τ)B̄(τ′) dτ dτ′`. License:
`(I×I)^c ⊆ ({τ∉I}×ℝ) ∪ (ℝ×{τ′∉I})`, subadditivity of the absolute
integral (finite by (J1)), and the swap symmetry `K(τ,τ′) = K(τ′,τ)`,
`W(τ,τ′) = W(τ′,τ)` (the latter because `W = avg_χ ν_χ(τ)ν_χ(τ′)` with
real-valued `ν_χ`, brief B.1(a)). Survives verbatim with `|νν′| → B̄B̄′`.

**P9** (*E₂, kernel linearization*).
"`K² ≤ aL²|K| ≤ L² Σ_{k<d} ψ(τ−τ_k)ψ(τ′−τ_k)`."
**UNCHANGED** — (5.7) plus `a ≤ 1` (2.14); kernel-only.

**P10** (*E₂, factorization*).
`|E₂| ≤ 2L² Σ_{k<d} (∫_{τ∉I} ψ(τ−τ_k) B̄(τ) dτ)(∫_ℝ ψ(τ′−τ_k) B̄(τ′) dτ′)`.
**MODIFIED** by `|ν_X| → B̄` in both factors. Interchange of the finite
`k`-sum with the integrals licensed by (J5) (§5).

**P11** (*E₂, second factor*). [SOURCE]: range `|τ′−τ_k| ≤ 2T` gives
`|τ′| ≤ 4T`, contributes `≤ 2Ψ₀B`; range `r = |τ′−τ_k| > 2T` gives
`|τ′| ≤ 2r`, `|ν| ≤ B + log(r/T)`, `ψ(r) ≤ c_B r^{−2}`, contributes `≪ B/T`;
total `≤ 3Ψ₀B`.
**MODIFIED**: this is one of the two places where (5.4)'s two branches are
used (brief §6, bullet 2). Under the substitution the branches become (F2)
on the bounded range and (F1) on the unbounded range:

* `|τ′ − τ_k| ≤ 2T` ⇒ `|τ′| ≤ 4T` (as `τ_k ∈ [T, 2T]`) ⇒
  `B̄(τ′) ≤ 0.51ℓ` by (F2); contribution
  `≤ 2Ψ₀ · 0.51ℓ = 1.02 Ψ₀ ℓ`.
* `r := |τ′ − τ_k| > 2T` ⇒ `|τ′| ≤ τ_k + r ≤ 2T + r < 2r` ⇒
  `B̄(τ′) ≤ (1/2)(ℓ + log(2 + 2r/T)) ≤ (1/2)(ℓ + log(4r/T))` by (F1);
  with `ψ(r) ≤ c_B r^{−2}` (E-min), contribution
  `≤ 2·(c_B/2)∫_{2T}^∞ r^{−2}(ℓ + log(4r/T)) dr
   = c_B[(ℓ)/(2T) + (log 8 + 1)/(2T)] ≤ c_B ℓ/T` for `q ≥ q₀`
  (using `∫_Δ^∞ r^{−2} log(cr) dr = (log(cΔ)+1)/Δ` with `c = 4/T, Δ = 2T`).

Total: second factor `≤ 1.02Ψ₀ℓ + c_Bℓ/T ≤ (1.02 + o(1))Ψ₀ℓ ≤ 1.1 Ψ₀ ℓ`
uniformly in `k < d`, for `q ≥ q₀`. [SOURCE]'s `3Ψ₀B` becomes `1.1Ψ₀ℓ`:
survives, with `B → ℓ` up to absolute constants and **no** `√X`.

**P12** (*E₂, the `σ` bounds*). `σ(τ) := Σ_{k<d} ψ(τ−τ_k)` satisfies
`σ(τ) ≤ ψ(Δ) + (1/h)∫_Δ^∞ψ ≤ ψ(Δ) + (L/2π)min(Ψ₀, c_B/Δ)` and
`σ(τ) ≤ dψ(Δ) ≤ d c_B/Δ²`, `Δ := dist(τ, I)`.
**UNCHANGED** — kernel/lattice-only (monotonicity of `ψ`: the corrected
envelope (E-env) is a min of decreasing functions on `r > 0`, hence
decreasing, as required for the comparison of the sum with the integral).
Also the identity "sum over `k` of the first factor
`= ∫_{τ∉I} B̄(τ)σ(τ)dτ`" survives (finite sum, license (J5)).

**P13** (*E₂, first factor, near range `Δ ≤ 2T`*). This is the second place
where (5.4)'s bounded-range branch is used (`|τ| ≤ 4T`, `|ν_X| ≤ B`).
**MODIFIED**: `Δ ≤ 2T ⇒ |τ| ≤ 4T ⇒ B̄(τ) ≤ 0.51ℓ` (F2), and

```
∫_{τ∉I, Δ≤2T} B̄σ ≤ 2·0.51ℓ ∫₀^{2T} [ψ(Δ) + (L/2π) min(Ψ₀, c_B/Δ)] dΔ
                 ≤ 1.02ℓ [Ψ₀ + (L/2π) c_B (1 + log(2TΨ₀/c_B))],
```

(the leading `2` for the two sides of `I`; the inner integral split at
`Δ = c_B/Ψ₀`: `∫₀^{2T} min(Ψ₀, c_B/Δ)dΔ = c_B + c_B log(2TΨ₀/c_B)`).
**Named logarithm — the critical one**:
`log(2TΨ₀/c_B) = log T + log Ψ₀ + log(2/c_B)`, where
`log T = (2+ε₀) log log q = (2+ε₀)(log ℓ)(1+o(1))` by (S5), and
`log Ψ₀ ≤ log(4 + 2log(c_B L/4)) = O(log log L) = O(log log ℓ)`, which is
`o(log T)`. In [SOURCE] this same step produced `log T ≈ l` (there `T` is
the free large parameter), and that is where Lemma 5.4's factor `l` in
`O(Ll log l (l²+X))` comes from. In the family setting `log T` is **not**
`≍ ℓ` but `≍ (2+ε₀) log ℓ` — the single most consequential change of size
in the whole transfer. Hence this piece is
`≤ (0.51/π) c_B L ℓ (1 + log T + log Ψ₀ + O(1)) + 1.02 ℓΨ₀
 ≤ C c_B L ℓ log T` for `q ≥ q₀` (the `ℓΨ₀ ≤ ℓ·C log L ≤ Lℓ` term and all
constants absorbed, `log T → ∞`).

**P14** (*E₂, first factor, far range `Δ > 2T`*). Third use of (5.4), the
unbounded-range branch. **MODIFIED**: `Δ > 2T ⇒ |τ| ≤ 2Δ` (if `τ > 2T`
then `τ = 2T + Δ < 2Δ`; if `τ < T` then `|τ| ≤ max(Δ − T, 0) < Δ`), so
`B̄(τ) ≤ (1/2)(ℓ + log(2 + 2Δ/T)) ≤ (1/2)(ℓ + log(4Δ/T))` by (F1); with
`σ ≤ d c_B/Δ²` (P12):

```
∫_{Δ>2T} B̄σ ≤ 2 ∫_{2T}^∞ d c_B Δ^{−2} · (1/2)(ℓ + log(4Δ/T)) dΔ
            = d c_B [ (ℓ)/(2T) + (log 8 + 1)/(2T) ]
            ≤ d c_B ℓ / T   ≤ (L T/2π) c_B ℓ / T = c_B L ℓ / 2π,
```

for `q ≥ q₀`. No logarithm is produced here (the `log(4Δ/T)` integrates to
an absolute constant against `Δ^{−2}` at scale `Δ ≍ T`). Survives with
`B + log(Δ/T) → (1/2)(ℓ + log(4Δ/T))`.

**P15** (*E₂, first-factor total*). [SOURCE]: `∫_{τ∉I}|ν_X|σ ≪ BLl`.
**MODIFIED**: adding P13 + P14,

```
Σ_{k<d} ∫_{τ∉I} ψ(τ−τ_k) B̄(τ) dτ = ∫_{τ∉I} B̄ σ ≤ C₂ c_B L ℓ log T,
```

`C₂` absolute. The [SOURCE] factor `l` (which there `= log T + O(1)`) is
replaced by `log T = (2+ε₀)(log ℓ)(1+o(1))` — named and bounded.

**P16** (*E₂ conclusion*). [SOURCE]: `|E₂| ≪ L² · Ψ₀B · BLl ≪ L³B²l log L`.
**MODIFIED**: `|E₂| ≤ 2L² · (1.1Ψ₀ℓ) · (C₂ c_B Lℓ log T)
≤ C₃ c_B L³ ℓ² Ψ₀ log T ≤ C₄ c_B L³ ℓ² (log L)(log T)`. Both logarithms
named: `Ψ₀ ≤ C log L` (envelope mass, from P11's second factor) and
`log T` (from P13). Full form in §4, display (E₂-final).

**P17** (*collection*). "`L² tr G̃² = L²M + O(L³B²l log L)`; divide by `L²`
and use `B² ≪ l² + X`, `log L ≤ log l`."
**MODIFIED**: `L² avg_χ tr G̃_χ² = L²M̄ + O(c_B L³ℓ²(log L)(log T))`; divide
by `L²`:

```
avg_χ tr G̃_χ² = M̄ + O( c_B L ℓ² (log L)(log T) ).
```

The step "`B² ≪ l² + X`" is **deleted** — no `X` ever appears; that was the
whole disease and it is gone. The step "`log L ≤ log l`" survives as
`log L = log ℓ + O(1/log log q) ≤ log ℓ` (S3), used only for cosmetics.

No step of the proof FAILS; P0, P2, P3, P7, P8, P10, P11, P13, P14, P15,
P16, P17 are MODIFIED as shown, and P1, P4, P5, P6, P9, P12 are UNCHANGED.

---

## 3. The bound for `E₁`

All steps below are on the region `I×I` (§6.2 for why not `ℝ²`).

**(E₁-1) Kernel and majorant.** By P1, P2 and (5.7),

```
|E₁| ≤ ∬_{I×I} |K² − K_∞²| |W| ≤ 2aL² B̄_I² ∬_{I×I} |K_out(τ,τ′)| dτ dτ′,
|K_out(τ,τ′)| ≤ Σ_{k∉[0,d)} ψ(τ−τ_k) ψ(τ′−τ_k),      B̄_I² ≤ 0.229 ℓ²  (F3).
```

**(E₁-2) Interchange and factorization** (license (J4), §5):

```
|E₁| ≤ 2L² B̄_I² Σ_{k∉[0,d)} ( ∫_I ψ(τ − τ_k) dτ )² .
```

**(E₁-3) The lattice-tail sum, with constants.** By P4:
for `k ∈ {d, d+1}` use `∫_I ψ(τ−τ_k)dτ ≤ ∫_ℝ ψ = 2Ψ₀` (two terms,
total `2(2Ψ₀)² = 8Ψ₀²`); for `k = −j, j ≥ 1` and `k = d+1+j, j ≥ 1`,
`dist(τ_k, I) ≥ jh`, so by (E-tail)
`∫_I ψ(τ−τ_k)dτ ≤ ∫_{jh}^∞ ψ ≤ min(Ψ₀, c_B/(jh))`. Splitting the `j`-sum
at `J := c_B/(hΨ₀)` (note `J = c_B L/(2πΨ₀) ≥ 1` for `q ≥ q₀`, since
`L ≫ Ψ₀ ≍ log L`):

```
Σ_{j≥1} min(Ψ₀, c_B/(jh))² ≤ J Ψ₀² + Σ_{j>J} (c_B/h)² j^{−2}
                            ≤ (c_B/h)Ψ₀ + (c_B/h)²·(1/J) = 2 c_B Ψ₀ / h .
```

Hence, with the factor 2 for the two sides,

```
Σ_{k∉[0,d)} ( ∫_I ψ(τ−τ_k) dτ )² ≤ 8Ψ₀² + 4 c_B Ψ₀/h
                                  = 8Ψ₀² + (2/π) c_B Ψ₀ L ≤ 10Ψ₀² + 6c_BΨ₀/h,
```

matching [SOURCE]'s display with `c_ϱ = c_B`. **Named logarithms in this
step**: exactly one, `Ψ₀ = 4 + 2 log(c_B L/4)` — the envelope mass of
(2.18) — entering linearly through the `j`-sum split; the factor `L` is
`2π/h`, not a logarithm. The additive `8Ψ₀²` term carries `(log L)²` but no
`L`, and is dominated by `(2/π)c_BΨ₀L` since `Ψ₀ ≤ C log L = o(L)`.

**(E₁-4) Conclusion for `E₁`.** Combining (E₁-1)–(E₁-3) with `a ≤ 1`:

```
(E₁-final)   |E₁| ≤ 2L² · 0.229ℓ² · (8Ψ₀² + (2/π) c_B Ψ₀ L)
                  ≤ 0.30 c_B L³ ℓ² Ψ₀            (q ≥ q₀(ε₀))
                  ≤ C c_B L³ ℓ² log L,           C absolute,
```

i.e. exponents `α = 3` (in `L`), `β = 2` (in `ℓ`), `γ = 1` (in `log L`),
`δ = 0`, no other factors; the single logarithm is `Ψ₀` (envelope mass).
Using (S3), `log L ≤ log ℓ` for `q ≥ q₀`, so also
`|E₁| ≤ C c_B L³ ℓ² log ℓ`. Compare [SOURCE]'s `|E₁| ≪ L³B² log L`: the
substitution `B² → B̄_I²` is the only change, and it is licensed because
`E₁` lives on the bounded region `I×I` where `B̄ ≤ 0.478ℓ` is a genuine
constant bound — the non-uniform growth of `B̄` never enters `E₁`.

---

## 4. The bound for `E₂`

**(E₂-1) Symmetrization** (P8, license (J1)):

```
|E₂| ≤ 2 ∬_{τ∉I, τ′∈ℝ} K(τ,τ′)² B̄(τ) B̄(τ′) dτ dτ′ .
```

**(E₂-2) Kernel linearization and factorization** (P9, P10, license (J5)):

```
|E₂| ≤ 2L² Σ_{0≤k<d} F₁(k) F₂(k),
F₁(k) := ∫_{τ∉I} ψ(τ−τ_k) B̄(τ) dτ,      F₂(k) := ∫_ℝ ψ(τ′−τ_k) B̄(τ′) dτ′ .
```

**(E₂-3) Second factor, uniformly in `k`** (P11): splitting at
`|τ′ − τ_k| = 2T`,

```
F₂(k) ≤ 2Ψ₀ · sup_{|τ′|≤4T} B̄(τ′)  +  ∫_{|r|>2T} c_B r^{−2} · (1/2)(ℓ + log(4|r|/T)) dr
      ≤ 1.02 Ψ₀ ℓ + c_B ℓ/T  ≤  1.1 Ψ₀ ℓ                    (q ≥ q₀(ε₀)).
```

**Named logarithm**: `Ψ₀ ≤ C log L` again (envelope mass over the bounded
range); the unbounded range contributes no logarithm (the weight
`log(4r/T)` integrates against `r^{−2}` at scale `r ≍ T` to `(log 8 + 1)/(2T)`,
an absolute constant over `T`). This is where (5.4)'s two branches were
used; both are now supplied by (F1)/(F2), with no `√X`.

**(E₂-4) First factor, summed over `k`** (P12–P15): with
`σ(τ) = Σ_{k<d} ψ(τ−τ_k)` and `Δ = dist(τ, I)`,

```
Σ_{k<d} F₁(k) = ∫_{τ∉I} B̄(τ) σ(τ) dτ
  ≤ 1.02 ℓ [ Ψ₀ + (c_B L/2π)(1 + log(2TΨ₀/c_B)) ]        (Δ ≤ 2T, P13)
  +  c_B L ℓ / 2π                                          (Δ > 2T, P14)
  ≤ C₂ c_B L ℓ log T                                       (q ≥ q₀(ε₀)),
```

`C₂` absolute. **Named logarithms**: `log(2TΨ₀/c_B) = log T + log Ψ₀ +
log(2/c_B)`, with `log T = (2+ε₀)(log ℓ)(1+o(1))` (S5) the dominant term
and `log Ψ₀ = O(log log ℓ) = o(log T)`; the `Δ > 2T` branch and the `ℓΨ₀`
term contribute no additional logarithm beyond what `log T` absorbs.

**(E₂-5) Conclusion for `E₂`.** Combining,

```
(E₂-final)   |E₂| ≤ 2L² · (1.1 Ψ₀ ℓ) · (C₂ c_B L ℓ log T)
                  ≤ C′ c_B L³ ℓ² Ψ₀ log T
                  ≤ C″ c_B L³ ℓ² (log L)(log T),        C′, C″ absolute,
```

exponents `α = 3`, `β = 2`, one factor `log L` (named: `Ψ₀`, from the
second factor's bounded range) and one factor `log T` (named: the
`∫ dΔ/Δ` between the scales `Δ ≍ c_B/Ψ₀` and `Δ ≍ T` in P13), and nothing
else. Substituting (S3), (S5):

```
|E₂| ≤ C‴ (2+ε₀) c_B L³ ℓ² (log ℓ)²            (q ≥ q₀(ε₀)).
```

Contrast with [SOURCE]'s `|E₂| ≪ L³B²l log L`: the factor `l` there is, in
its own proof, `log T` (produced at the same P13 step); in [SOURCE]'s
setting `log T = l + log 2π`, while in the family setting
`log T = (2+ε₀) log log q ≍ log ℓ`. A transcription that mechanically kept
"`l`" (i.e. `ℓ`) instead of `log T` would have produced `L³ℓ³ log ℓ` and a
mixed-scale ratio `ℓ³ log ℓ/T = (log q)^{1−ε₀+o(1)}`, **failing for
`ε₀ ≤ 1`**; the correct reading of the proof gives `log T ≍ (2+ε₀) log ℓ`
and rescues the claim for every `ε₀ > 0`. This is the decisive point of
the whole verification.

**Combined final error bound** (requirement 1.1.5; constants `C₀`
absolute, `c_B` the (2.13)-constant of the profile `ϱ_B`, `q ≥ q₀(ε₀)`):

```
(E-final)  |E₁| + |E₂| ≤ C₀ c_B L³ ℓ² (log L)(log T)
                        ≤ C₀′ c_B (2+ε₀) · L³ ℓ² (log ℓ)² ,
```

i.e. in the template of requirement 5: `α = 3`, `β = 2`, `γ = 1` (as
`log L`), `δ = 1` (as `log T/(2+ε₀) = (1+o(1)) log ℓ`), all other
exponents `0`; equivalently `γ = 0, δ = 2` after (S3)/(S5) conversion with
the explicit prefactor `(2+ε₀)`. Every logarithm is one of: `Ψ₀ =
4 + 2log(c_B L/4)` (twice: once in `E₁`, once in `E₂`'s second factor) and
`log T = (2+ε₀) log log q` (once, in `E₂`'s first factor). There are no
unnamed logarithms; no factor `log q`, `√X`, or `X` occurs.

---

## 5. Interchange and convergence justifications, collected

**(J1) Per-character absolute convergence of the master integral.** For
each `χ ≠ χ₀`,

```
∬_{ℝ²} K(τ,τ′)² |ν_χ(τ)ν_χ(τ′)| dτ dτ′
  ≤ aL² Σ_{0≤k<d} ( ∫_ℝ ψ(τ−τ_k) B_χ(τ) dτ )²  <  ∞ ,
```

because (i) `K² ≤ aL²|K| ≤ aL² Σ_{k<d} ψ(τ−τ_k)ψ(τ′−τ_k)` ((5.7), a
finite sum of nonnegative product terms, so Tonelli factorizes each term),
and (ii) each `∫ ψ(τ−τ_k)B_χ(τ)dτ < ∞` since `ψ(r) ≤ min(L, c_B/r²)`
(E-min) and `B_χ(τ) ≤ ℓ + 4√X + log⁺(|τ|/T)` (5.4-fam) grows only
logarithmically: `∫^∞ r^{−2} log r dr < ∞`. The per-character `√X` is a
(huge) constant in `τ` and harmless for convergence. This licenses (5.6)'s
sum–integral interchange per character exactly as [SOURCE] states it, and
makes `∬_{ℝ²} K² ν_χν_χ′` an absolutely convergent integral.

**(J2) Commuting `avg_χ` with the integrals.** `avg_χ` is a *finite*
average over `q − 2` characters. For any finite family of absolutely
convergent integrals, `avg_χ ∬ (…)_χ = ∬ avg_χ (…)_χ` by linearity of the
integral; the needed absolute convergence is (J1). Hence
`avg_χ ∬_{ℝ²} K²ν_χν_χ′ = ∬_{ℝ²} K² W`, and the same commutation holds
over any measurable subregion (`I×I`, `(I×I)^c`, `{τ∉I}×ℝ`). This is
B.6's asserted commutation, now verified.

**(J3) The `E₁/E₂` splitting.** `ℝ² = (I×I) ⊔ (I×I)^c` and, on `I×I`,
`K² = K_∞² + (K² − K_∞²)`. Additivity over the disjoint regions is licit
because `∬_{ℝ²}K²|W| < ∞` (by (J1)+(J2), `|W| ≤ avg_χ |ν_χν_χ′|`).
Inserting/removing `K_∞²` on `I×I` is licit because
`∬_{I×I} K_∞²|W| ≤ (aL²)² B̄_I² |I|² < ∞` (bounded integrand, bounded
region — using `|K_∞| ≤ aL²` from (5.7) and (F3)). Note this finiteness
holds **only** on the bounded region: on `ℝ²` the same integral diverges
(§6.2), which is exactly why the splitting must be done in this order.

**(J4) `E₁`'s `k`-sum ↔ integral interchange.** The bound (E₁-2) needs
`∬_{I×I} Σ_{k∉[0,d)} ψψ′ |W| = Σ_{k∉[0,d)} ∬_{I×I} ψψ′|W|`. All terms are
nonnegative; Tonelli for counting measure × Lebesgue measure applies
unconditionally, and the right-hand side is finite by (E₁-3):
`Σ_{k∉[0,d)} (∫_I ψ(τ−τ_k)dτ)² ≤ 10Ψ₀² + 6c_BΨ₀/h < ∞`. The exhibited
majorant is `B̄_I² Σ_{k∉[0,d)} ψ(τ−τ_k)ψ(τ′−τ_k)` on `I×I`.

**(J5) `E₂`'s `k`-sum ↔ integral interchange.** The sum `Σ_{0≤k<d}` is
finite (`d < ∞`), so the interchange with `∬_{τ∉I,τ′∈ℝ}` is plain
linearity once each term is absolutely convergent:
`∬ ψ(τ−τ_k)ψ(τ′−τ_k) B̄(τ)B̄(τ′) = F₁(k)F₂(k) < ∞` by Tonelli
(nonnegative product structure) and the finiteness of `F₁, F₂` shown in
(E₂-3)/(E₂-4) — with majorant `ψ(r) ≤ min(L, c_B/r²)` against
`B̄ ≤ (1/2)(ℓ + log(2+|τ|/T))` (F1).

**(J6) Where Fubini is *not* available.** `∬_{ℝ²} K_∞² |W| = +∞` (proof in
§6.2). Consequently no decomposition may subtract `∬_{ℝ²}K_∞²W` as a
standalone object; B.6's `E₁`-display does exactly that and is therefore
formally divergent (correction (C-a)). [SOURCE]'s proof never forms it —
its `K_∞²` insertion happens only on `I×I` (J3) — so Lemma 5.4's actual
argument is unaffected.

---

## 6. The main term and the ratio; the four remaining checkpoints

### 6.1 (T2): the size of the main term

At the `tr G̃²` scale the main term is `M̄ = ∬_{I×I} Φ(τ−τ′)² W`.
Decompose `W = W_μ + 2W_{μP} + W_P` per the splitting
`ν_χ = μ_{κ(χ)} + P_{X,χ}` (B.1), i.e.
`W_μ := avg_χ μ_{κ(χ)}(τ)μ_{κ(χ)}(τ′)`, etc.

*Archimedean part, two-sided.* By B.3 Step 6 (quoted):
`|μ_κ(τ) − (1/2π)log(q|τ|/2π)| ≤ τ^{−2}` for `|τ| ≥ 1`, so on `I`
(`τ = uT`, `u ∈ (1,2]`): `μ_κ(τ) = (1/2π)(ℓ + log u) + O(T^{−2})`, hence
pointwise on `I×I`

```
ℓ²/4π² (1 − o(1)) ≤ W_μ(τ,τ′) ≤ (ℓ + log 2)²/4π² (1 + o(1)).
```

Also `∬_{I×I} Φ(τ−τ′)² dτ dτ′ = ∫_{|x|<T} Φ(x)²(T−|x|)dx
= T∫_ℝΦ² − O(T∫_{|x|≥T}Φ²) − O(∫_ℝ Φ²|x|dx) = 2πbLT − O(T·c_B²T^{−3}) −
O(log L) = 2πbLT(1 − o(1))`, using `∫Φ² = 2πbL`, `Φ(x)² ≤ c_B²x^{−4}`
(E-env), and `∫Φ²|x| ≪ log L` (2.18). Therefore

```
M̄_μ := ∬_{I×I} Φ² W_μ  =  Θ( b L T ℓ² / 2π )  =  Θ( L T ℓ² ),
```

with `b = 1 − O(1/L)` (2.14). Since `ℓ/L = 1 + o(1)` (S2),
`LTℓ² = (1+o(1)) L²Tℓ`: **the archimedean main term is `≍ L²Tℓ`, exactly
(T2)'s size.** (Named logarithm in this evaluation: the single `log L`
from `∫Φ²|x|dx ≪ log L`, an `o(1)` relative correction.)

*The remaining parts, upper bound.* By Cauchy–Schwarz over the family and
Lemma F(iii): `(avg_χ P_{X,χ}(τ)²)^{1/2} ≤ (1/π)(avg|S_χ(τ)|²)^{1/2}
≤ (1/π)(L(L+2))^{1/2}(1+o(1)) ≤ 0.33 L` uniformly in `τ`; and
`|W_{μP}| ≤ M(τ)·0.33L ≤ 0.16 ℓ L`, `|W_P| ≤ 0.11 L²` on `I×I`. Hence
`|M̄ − M̄_μ| ≤ (0.32ℓL + 0.11L²)·2πbLT ≪ LTℓ² `: the full main term
satisfies `M̄ ≪ L²Tℓ`, same order.

*The caveat (ground rule 8).* A two-sided `M̄ ≍ L²Tℓ` requires that
`2M̄[μP] + M̄[PP]` not cancel `M̄_μ` from below. The pointwise
Cauchy–Schwarz bounds above are of the *same order* as `M̄_μ`
(`0.32ℓL + 0.11L² ≈ 0.43ℓ²` versus the lower bound `ℓ²/4π² ≈ 0.025ℓ²`), so
they cannot exclude cancellation; deciding it requires evaluating
`M̄[P,P]` and `M̄[μ,P]` — [SOURCE] §5.4 beyond Proposition 5.5 (not quoted
in the brief) and, in the family setting, precisely the `mn ≡ ±1` classes
that B.5 assigns to (R1), not (R2). **This quantity is genuinely not
determined by the brief.** I therefore carry it symbolically: write
`M̄ = M̄_μ + R` with `M̄_μ ≍ L²Tℓ` proved and `R ≪ L²Tℓ` proved; (T2)'s
two-sided claim `M̄ ≍ L²Tℓ` is *consistent with* and *upper-bounded by*
the brief's material, and its lower-bound half is assumed exactly as
(T2) asserts it (it is [ARTICLE]'s claim about its own main term, resting
on its (R1)/§5.4 analysis, outside Lemma 5.4's scope). Nothing in
Lemma 5.4's own statement — `avg tr G̃² = M̄ + O(error)` — needs it.

### 6.2 Region for `E₁`: `I×I` versus `ℝ²` (correction (C-a))

B.6's display defines `E₁ := ∬_{ℝ²}(K_d² − K_∞²) ν(τ)ν(τ′) dτdτ′`. As
written, run on `W`, this integral **diverges**:

* `∬_{ℝ²} K_d² |W| < ∞` by (J1)–(J2) — the finite lattice kernel decays
  off `I×I`.
* `∬_{ℝ²} K_∞² W = +∞`. Proof: `K_∞² = L²Φ(τ−τ′)²`. Near the diagonal,
  `Φ(x) ≥ aL − |x|·sup|Φ′| ≥ aL − |x|·aL²/2 ≥ aL/2` for `|x| ≤ 1/L`
  (since `|Φ′(x)| ≤ ∫ |u|φ(u)²du ≤ (L/2)∫φ² = aL²/2`). On the strip
  `S_τ* := {(τ,τ′) : τ ≥ τ*, |τ−τ′| ≤ 1/L}`:
  `W = W_μ + 2W_{μP} + W_P` with `|2W_{μP} + W_P| ≤ 2M(τ)·0.33L + 0.11L²`
  uniformly (Lemma F(iii) is `τ`-uniform), while
  `W_μ ≥ ((1/2π)log(q τ/2π) − 1)² (1 − o(1)) → ∞` as `τ → ∞` (B.3's
  two-sided Stirling bound). Choose `τ* = τ*(q)` with
  `(1/2π)² log²(qτ*/2π) ≥ 2(0.66 M L + 0.11L²) + 1`, e.g.
  `τ* = e^{10L}/q`; then `W ≥ 1` on `S_τ*`, so
  `∬_{S_τ*} K_∞² W ≥ L²(aL/2)²·(1/L)·∫_{τ*}^∞ 1 dτ = +∞.`
  (All interchanges here are Tonelli on a nonnegative integrand.)

Hence `∬_{ℝ²}(K_d² − K_∞²)W` is of the form (finite) − (+∞): not a
convergent integral, and Fubini-type manipulations on it are void. The
correct object is [SOURCE]'s own `E₁ = ∬_{I×I}(K²−K_∞²)W` (decomposition
(D)), for which everything in §3 holds. What difference does the region
make to the *bound*? None beyond existence: had the `ℝ²` version
converged, the extra region would only have added mass; but it does not
converge, so the `I×I` reading is not optional — it is the only one under
which B.6's import is meaningful. (B.6's own hedge "E₂ := the
I′-truncation error", without a display, is consistent with the `I×I`
reading; and B.5 concedes the two-dimensional analogues were "not
established". This is the sharpest sense in which the un-checked step was
genuinely unfinished, yet fixable.)

Related correction (C-c): B.6's "resulting accounting" asserts the
lattice-tail piece is `≪ B̄²L·(envelope mass beyond the lattice) ≪
ℓ²L(qT)^{−K′}`, reading the outside-lattice envelope mass as a Gevrey tail
at distance `≥` the window length. That is geometrically wrong: the
nearest outside lattice points `τ_{−1}, τ_{d+1}` sit at distance `≤ h =
2π/L` from `I`, where the envelope mass is `≍ Ψ₀`, not exponentially
small; the true size of `E₁` is the `≍ L³ℓ²Ψ₀` of (E₁-final) (up to the
constant), which is *larger* than B.6's intermediate claim but *smaller*
than its collected claim `L³ℓ²·(log-factors)`. So (T1) survives while the
intermediate accounting does not.

### 6.3 `I` versus `I′` (margins `D₀ ≍ ℓ²`)

If the truncation window is `I′ = (T − D₀, 2T + D₀]` instead of `I`
(B.6's phrase "the `I′`-truncation error"), every step of §§3–4 goes
through with these cosmetic changes: `|I′| = T + 2D₀ = T(1 + O(ℓ^{−ε₀}))`
by (S6) and `D₀ ≍ ℓ²` (Corollary (tail): `D₀ = (3λ/8)²(1+ε₀/4)²ℓ²`); on
`I′`, `|τ| ≤ 2T + D₀ ≤ 3T`, so (F2) applies unchanged (`log(2+3) < log 6`);
the lattice `{τ_k}_{0≤k<d} ⊂ [T, 2T] ⊂ I′`, so all distance bounds
`dist(τ_k, (I′)^c) ≥ dist(τ_k, I^c)` only improve; `log(2T·Ψ₀/c_B)` in
P13 becomes `log(3TΨ₀/c_B) = log T + O(log log ℓ)`, unchanged to leading
order. The main term becomes `∬_{I′×I′}Φ²W = M̄·(1 + O(D₀/T)) + O(ℓ²·D₀·L·…)`
— relative change `O(ℓ^{−ε₀}) = o(1)` (this is exactly Corollary (tail)'s
`D₀ℓ = o(Tℓ)`, which *requires* `ε₀ > 0`). Additionally, with the Gevrey
branch of the envelope, the mass beyond distance `D₀` is
`∫_{D₀}^∞ ψ ≪ C_ϱ √D₀ e^{−(2/3)√D₀} = e^{−(1+o(1))(2/3)·(3λ/8)(1+ε₀/4) ℓ}
= q^{−c(ε₀)+o(1)}`, superpolynomially small in `q` — so a truncation at
distance `D₀` outside `I′` even enjoys power-of-`q` savings. Conclusion:
no step changes; only implied constants and `o(1)`'s.

### 6.4 The A.4 strip factor `e^{L|y|/2}` (`√X` after squaring)

No step of Lemma 5.4's proof, nor any step above, evaluates `φ̂` (or `Φ`)
off the real axis: the explicit formula (Prop. 2.1 / its family import)
has already converted all zero-sums into integrals of `ν_χ` over `ℝ`
before Lemma 5.4 begins, and (2.20)'s spectral form is not re-opened
(brief §4.0). Hence A.4's factor `e^{L|y|/2} ≤ X^{1/4}` (and `X^{1/2}`
after squaring) is never incurred. The only appearances of `√X` anywhere
in this derivation are inside the per-character constant `B_χ` of (J1),
used solely as a Fubini license and never in an estimate.

### 6.5 (T3): the ratio, for every fixed `ε₀ > 0`

The scale bookkeeping (correction (C-d)). `E₁, E₂` live at the
`L² tr G̃²` scale (display (D)); the main term at that scale is `L²M̄`.
Equivalently, at the `tr G̃²` scale the error is `(|E₁|+|E₂|)/L²` and the
main term is `M̄`. (T2)'s `L²Tℓ` is the size of `M̄` (§6.1), i.e. the
`tr G̃²`-scale main term; (T1)'s `L³ℓ²·(log-factors)` is the
`L²tr G̃²`-scale error. [ARTICLE]'s (T3) divides the latter by the former
— scales mixed by a factor `L²` — obtaining `Lℓ/T`. Both consistent
computations give the same, smaller, ratio:

```
matched (tr G̃² scale):    [(|E₁|+|E₂|)/L²] / M̄
   ≤ [C₀′ c_B (2+ε₀) L ℓ² (log ℓ)²] / [c₀ L² T ℓ]
   = (C₀′c_B/c₀)(2+ε₀) · (ℓ/L) · (log ℓ)² / T
   = O_{ε₀}( (log ℓ)² / T )
   = O( (2+ε₀) (log log q)² / (log q)^{2+ε₀} )  →  0,
```

using `M̄ ≥ c₀L²Tℓ` ((T2), §6.1 caveat) and `ℓ/L → 1` (S2). Under
[ARTICLE]'s own (mixed-scale, conservative) comparison:

```
mixed:   (|E₁|+|E₂|) / (L²Tℓ)
   ≤ C₀′ c_B (2+ε₀) L³ℓ²(log ℓ)² / (L²Tℓ)
   = C₀′ c_B (2+ε₀) · Lℓ (log ℓ)² / T
   = (1+o(1)) C₀′ c_B (2+ε₀) · ℓ² (log ℓ)² / T .
```

Requirement 1.1.3 case statement: in the mixed reading we are in the case
`ℓ² (log ℓ)^c / T` **with `c = 2`** — not in the fatal case
`ℓ^{2+δ}/T, δ > 0`. Explicitly, by (S1)/(S4)/(S6):

```
ℓ²(log ℓ)²/T = (1+o(1)) (log q)^{−ε₀} (log log q)²  →  0   as q → ∞,
```

for **every** fixed `ε₀ > 0`, because `(log log q)² = (log q)^{o(1)}`:
for any `ε₀ > 0` there is `q₁(ε₀)` with `(log log q)² ≤ (log q)^{ε₀/2}`
for `q ≥ q₁`, whence the ratio is `≤ (log q)^{−ε₀/2} → 0`. The exponent
of `log q` in the ratio is `−ε₀ + o(1) < 0`: **no positive power of
`log q` survives**. In the matched reading the ratio is
`(2+ε₀)(log log q)²(log q)^{−(2+ε₀)}(1+o(1))`, exponent `−(2+ε₀) + o(1)`,
with even more room (it would tolerate `ε₀ = 0`; the strict need for
`ε₀ > 0` in the program comes from `D₀/T = O(ℓ^{−ε₀})` in §6.3 and from
B.4's `X < q/2` margin, not from Lemma 5.4).

Verdict on the three claims:

* **(T1)** holds, with `(log-factors) = (log L)(log T) ≤ (2+ε₀)(log ℓ)²
  (1+o(1))`, every factor named ((E-final)); nothing larger hides in it.
* **(T2)** holds at the `tr G̃²` scale — `M̄ ≍ L²Tℓ` — with the
  archimedean part proved two-sidedly here and the no-cancellation lower
  bound for the prime part imported as (T2)'s own content (§6.1 caveat).
* **(T3)** holds for every fixed `ε₀ > 0`, with the corrected ratio
  `O((2+ε₀)(log log q)²(log q)^{−2−ε₀})` (matched scales); [ARTICLE]'s
  stated `≍ Lℓ/T = (log q)^{−ε₀+o(1)}` is a scale-mixing overestimate by
  `L²`·(named logs), but its `o(1)` conclusion is correct a fortiori.

---

## VERDICT

**VERDICT: CLOSES** — with the corrections (C-a)–(C-d) stated in the
executive summary and derived in §§1.3, 6.1, 6.2, 6.5, and with (T2)'s
prime-part lower bound carried as [ARTICLE]'s own assertion (outside
Lemma 5.4's scope; §6.1). Lemma 5.4's proof survives the substitution of
`B̄(τ)B̄(τ′)` for `B²` line by line: every kernel/geometry step is
unchanged, every density step is modified exactly as recorded in P0–P17,
and no step fails. The final display, for `q ≥ q₀(ε₀)`, with `C₀′`
absolute and `c_B = 4‖ϱ_B′‖_∞ + 4‖ϱ_B″‖₁` the (2.13)-constant of the
profile `ϱ_B` (finite; carried symbolically per ground rule 8):

```
|E₁| + |E₂|  ≤  C₀′ · c_B · L³ · ℓ² · (log L) · (log T)
             ≤  C₀′ · c_B · (2+ε₀) · L³ ℓ² (log ℓ)²        (α = 3, β = 2,
                γ = 1 in log L, δ = 1 in log T; equivalently δ = 2 in
                log ℓ with explicit prefactor (2+ε₀)),
```

where the two logarithms are, exhaustively: `Ψ₀ = 4 + 2 log(c_B L/4)`
(envelope mass, (2.18); produced in (E₁-3) and (E₂-3)) and
`log T = (2+ε₀) log log q` (produced in (E₂-4) at the `∫ dΔ/Δ` between
scales `c_B/Ψ₀` and `2T`). Ratio against the main term `M̄ ≍ L²Tℓ`
(error and main both at the `tr G̃²` scale):

```
[ (|E₁|+|E₂|)/L² ] / M̄  ≤  C · (2+ε₀) · (log ℓ)² / T
                         =  O( (2+ε₀) (log log q)² (log q)^{−2−ε₀} )  =  o(1),
```

and under [ARTICLE]'s conservative mixed-scale comparison
`(|E₁|+|E₂|)/(L²Tℓ) = O((log q)^{−ε₀}(log log q)²) = o(1)` — in both
readings `o(1)` for **every** fixed `ε₀ > 0`, with no surviving positive
power of `log q` (log q-exponents `−(2+ε₀)+o(1)` and `−ε₀+o(1)`
respectively).

---

## Confidence

**80%** (probability that the derivation above is correct as stated,
including the four corrections and the verdict). What would move it most:
seeing [SOURCE]'s actual §5.4–§5.6 evaluation of `M[P,P]` and `M[μ,P]`
(to discharge the §6.1 caveat and confirm the two-sided (T2)), and a
numerical value or bound for `c_B = 4‖ϱ_B′‖_∞ + 4‖ϱ_B″‖₁` at `ϱ = ϱ_B`
(to confirm it is the modest constant the argument treats it as).

## Three weakest steps

1. **§1.3.1 — transplanting (2.13)/(2.17)/(2.18) to `ϱ_B` with `c_ϱ = c_B`.**
   The brief never states `‖ϱ_B′‖_∞` or `‖ϱ_B″‖₁`; I argue finiteness from
   smoothness of `h(t)h(1−t)` and monotonicity for `‖φ′‖₁ = 2`, but if
   [ARTICLE]'s normalization made these grow with a hidden parameter (they
   should not — `w = 1` is fixed), the constant `c_B` would not be
   absolute and (E-mass) would change.
2. **§6.2 — the divergence of `∬_{ℝ²} K_∞² W` and hence of B.6's literal
   `E₁`-display.** It relies on `W_μ` dominating the family-uniform
   `|2W_{μP} + W_P| ≪ ℓL + L²` bound only for `τ ≥ e^{10L}/q` and on the
   `Φ′`-continuity estimate near the diagonal; a subtlety in the sign or
   size of `W` at such extreme heights (e.g. an unnoticed decay of the
   prime part interacting with `μ_κ`) would soften "divergent" to merely
   "not absolutely convergent", though correction (C-a) — that the `I×I`
   reading is the only licensed one — would stand either way.
3. **§6.1/§6.5 — the (T2) lower bound and the scale diagnosis (C-d).**
   The claim that [ARTICLE] mixed the `L²trG̃²` and `trG̃²` scales is my
   reconstruction of its intent from the sizes involved (`L³ℓ²` versus
   `L²Tℓ` cannot sit on one scale given Prop. 5.5); if [ARTICLE] intended
   some third normalization, the corrected ratio would change by fixed
   powers of `L ≍ ℓ` — though every candidate reading computed in §6.5
   still yields `o(1)` for every fixed `ε₀ > 0`.
