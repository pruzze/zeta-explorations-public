# COMPARISON — Experiment 5.4 (blind adjudication)

Comparator's note on method. I read `BRIEF.md` first, then `blind/X.md` and
`blind/Y.md`. Before consulting either solution's conclusions I recomputed the
load-bearing steps myself from the brief's verbatim source material (Lemma 5.4's
proof, (2.17)–(2.18), (5.4)–(5.7), Lemma F(iv), B.3 Step 6, §5.4/Prop. 5.5):
the lattice-tail sum, both growing-weight envelope integrals, the E₂
Δ-integral, the archimedean main term, and the final ratio. For Task 2 I formed
my adjudication from the brief's extracts first, and only then read
`latex/family-theorem.tex` (B.6 and §7/(G1)) and `full-read-review-v19.md`
§C-1. The two solvers are referred to only as X and Y throughout.

My independent baseline (used to grade both, derivation in Task 2 below):

```
|E₁| ≪ c_ϱ L³ ℓ² Ψ₀                          Ψ₀ = 4 + 2 log(c_ϱ L/4w) ≍ log L
|E₂| ≪ c_ϱ L³ ℓ² Ψ₀ (log T + log Ψ₀ + O(1))   log T = (2+ε₀) log log q
E₁+E₂ ≪ (2+ε₀) L³ ℓ² (log ℓ)² · O(1)          (log ℓ = log log q + o(1))
main term, ∬-scale:  L²M̄ = (b/2π) L³ T ℓ² (1+o(1))   (archimedean part)
true ratio:  ≍ (2+ε₀)(log log q)² (log q)^{−(2+ε₀)} = o(1) for every ε₀ ≥ 0.
```

Both solutions reach exactly this bound, by independent routes, with
consistent constants. That mutual confirmation, plus my recomputation, is the
basis of everything below.

---

## TASK 1 — Grading the two solutions

### 1. Solution X (1150 lines)

**(a) Verdict reached and supported — grade A.**
`VERDICT: CLOSES`, with three explicit corrections to B.6 (C1 envelope, C2
region, C3 lattice/window matching) and one to the target claims (T2). The
final display satisfies requirement 1.1.5 exactly: `|E₁|+|E₂| ≤
(c_ϱ/π)L³ℓ²Ψ₀(5/2 + log T + log Ψ₀)(1+o(1)) ≤ 20(2+ε₀)L³ℓ²(log L)(log ℓ)`,
`α=3, β=2, γ=1, δ=1`, each logarithm named with its producing step. The
verdict is supported by the derivation as written: every displayed inequality
of Lemma 5.4's proof is walked in order (§2.0–§2.19) and re-proved under the
substitution.

**(b) Line-by-line quality — grade A.**
- L- and T-powers: tracked exactly, with explicit numerical constants
  throughout (`B̄ ≤ ¼β²` with the `ℓ ≥ 51` threshold stated; `c_ϱ ≤ 31.3`
  *computed* from the brief's own `ϱ_B` and `I_b`: `‖ϱ_B′‖_∞ = e⁻⁴/I_b =
  2.605`, `‖ϱ_B″‖₁ = 2‖ϱ_B′‖_∞` by unimodality of `h(x)h(1−x)` — I verified
  both, including the unimodality claim).
- Logarithm naming: complete. Three factors (Ψ₀, log T, log Ψ₀), each with a
  table row naming the producing integral and its explicit bound (§4.2). The
  word "log-factors" is eliminated as required.
- Interchanges: collected in §5 with the majorant exhibited for each (the
  per-character master majorant (P)/(D), Tonelli for the k-sums, finite
  linearity for avg_χ). The observation that the bi-infinite form of the
  master majorant is *not* finite on ℝ² — and that this is the analytic
  content of B.6's region error — is exactly right.
- The single most consequential transfer fact — that SOURCE's factor `l` in
  `∫|ν_X|σ ≪ BLl` is `log T` in origin (SOURCE silently converts, valid there
  since `log T ≍ l`, invalid in the family where `log T = (2+ε₀)log log q ≪
  ℓ`) — is identified in §1.1/(S2) and carried correctly. I verified this
  against the verbatim proof: the display `≤ 2B(Ψ₀ + c_ϱ L log T)` precedes
  the `≪ BLl` transcription. This is correct and decisive.

**(c) Errors found on recomputation — grade A−.**
I recomputed every load-bearing step; the E₁ chain
(`½·(3/π) = 3/2π`, `Ψ₀ ≤ 2 log L + 9`, `3·31.3/π ≈ 30`), the E₂ chain
(`2/(2π) = 1/π`, the Δ-split at `c_ϱ/Ψ₀`, `∫₂^∞ u⁻² log(4u) du = (log 8+1)/2`),
the lattice geometry, and both ratio readings are all correct. Two blemishes:
1. §6.4, first counterfactual: with B.6(a)'s literal envelope, X computes the
   lattice-tail sum `≍ L²` by reusing `min(Ψ₀, c/(jh))` with `Ψ₀ ≍ L`. That
   formula's `c/Δ` branch is invalid for the literal envelope at `Δ < 1`
   (there `∫_Δ^∞ψ_B ≈ L(1−Δ)`, not `c/Δ`); the true damage is `Σ ≍ L³`,
   `|E₁| ≍ L⁵ℓ²`, i.e. X *understates* the counterfactual failure by a factor
   `L`. Direction-safe (the point "C1 is not cosmetic" holds a fortiori), but
   the printed size is wrong.
2. §6.1: X declares "(T2) as stated is wrong … understates by ≍ Lℓ ≍
   (log q)²" and guesses "(T2) has confused M with ∫_I ν". X's *number* is
   right (the correct normaliser for E₁+E₂ as defined is `L²M̄ ≍ L³Tℓ²`), but
   X never notices that `L²Tℓ ≍ LTℓ²` (since `L = λℓ`, `λ → 1`) — i.e. that
   (T2) is a *literally true* statement about `M̄` at the `tr G̃²` scale, and
   the defect is purely that (T3) divides across scales. The diagnosis is
   half-right and the guessed mechanism is wrong; X honestly flags this with a
   45% sub-confidence.

**(d) Honesty — grade A.**
Exemplary. Confidence 72% with a defined scale and *split* sub-confidences
(92% that the substitution survives; 45% on the T2 diagnosis) — the split
tracks exactly where the argument is soft. The three weakest steps (main-term
size undetermined by the brief; the transfer of (2.13)/(2.17)/(2.18) to ϱ_B;
the C3 lower bound being method-relative, not a lower bound on E₁ itself) are
genuinely the three weakest steps, and the third is a distinction (majorant
fails vs quantity is large) most solvers would not volunteer.

**X's distinctive verified contributions:** the explicit `c_ϱ ≤ 31.3`; the
divergence proof for B.6's ℝ² display (C2); the `I′×I′`-with-unextended-lattice
degradation `|E₁| ≍ L³ℓ⁴(log ℓ)²` (C3) — a real finding Y lacks; the
improvement `log T → ε₀ log log q + O(1)` for E₂ under `I′` (§4.5); the A.4
strip-factor audit (§4.3) and the `√X`-only-in-licences audit (§4.4).

**Overall X: A−.** A complete, explicit-constant certification with one
diagnostic soft spot (T2 mechanism) and one understated counterfactual.

### 2. Solution Y (847 lines)

**(a) Verdict reached and supported — grade A.**
`VERDICT: CLOSES`, with four corrections (C-a region, C-b envelope, C-c
lattice-tail size, C-d scale mixing). Final display `|E₁|+|E₂| ≤
C₀′c_B L³ℓ²(log L)(log T) ≤ C₀′c_B(2+ε₀)L³ℓ²(log ℓ)²`, exponents written,
both logarithms named with producing steps, ratio computed in both the matched
and the mixed reading. Supported by the P0–P17 pass.

**(b) Line-by-line quality — grade A−.**
- The P0–P17 decomposition of the proof is exact and each step carries a
  status (UNCHANGED/MODIFIED, none FAILS) with the modified form displayed.
- L/T-powers tracked exactly; logs named exhaustively (`Ψ₀` and `log T`, with
  `log Ψ₀` absorbed and said so). The `l`-is-really-`log T` point is made with
  full force (P13, §4 (E₂-5)) and correctly called "the decisive point of the
  whole verification".
- Interchange licences (J1)–(J6) are complete, and (J6) — where Fubini is
  *not* available — is a genuinely good touch: it localises exactly why B.6's
  ℝ² display is void while [SOURCE]'s order of operations is safe.
- One step down from X on explicitness: `c_B` is carried symbolically with
  the claim that its value is "not determined by the brief". That is
  over-cautious — the brief gives `ϱ_B` and `I_b` in closed form, so
  `c_B = c_ϱ` *is* determined (X computed 31.3 from exactly the brief's
  data). Permissible under ground rule 8, but weaker.

**(c) Errors found on recomputation — grade B+.**
The main derivation is fully correct (I verified the constant chains
`2·0.229·(2/π) = 0.29`, the F₂ split, the Δ-integral, the two-sided
archimedean main-term computation with the `Φ′` continuity bound
`|Φ′| ≤ aL²/2`, and the divergence strip argument with `τ* = e^{10L}/q`).
Two genuine defects:
1. **§6.3 (`I` vs `I′`) is wrong for E₁.** Y answers the brief's explicit
   checklist bullet with "every step goes through … no step changes; only
   implied constants and o(1)'s", on the grounds that the lattice sits inside
   `I′` so distances "only improve". That is true for the k ∈ [0,d) distances
   (E₂/σ), but false for E₁: if the truncation window is `I′×I′` with the
   lattice kept at `0 ≤ k < d`, the *omitted* points `τ₋₁, …` with `jh < D₀`
   lie inside `I′` at distance zero, `∫_{I′}ψ ≍ 2Ψ₀` each, `≍ D₀/h ≍ ℓ³` of
   them — X's (C3) degradation `|E₁| ≍ L³ℓ⁴(log ℓ)²`. Y simply missed the E₁
   side of the question. Mitigations: Y's own §1.5/§6.2 pins E₁ to `I×I` on
   independent (divergence) grounds, and under Y's matched-scale ratio even
   the degraded bound is o(1) — but the blanket claim as printed is false.
2. The same B.6(a)-envelope counterfactual understatement as X ((C-b) says
   `Σ ≍ L²`, `|E₁| ≪ L⁴ℓ²`; true `≍ L³`, `≍ L⁵ℓ²`) — a shared, direction-safe
   slip.

**(d) Honesty — grade A.**
Confidence 80% with a precise statement of what would move it (sight of
[SOURCE] §5.4–§5.6; a value for `c_B`). The three weakest steps are accurately
chosen, and §6.1's handling of the main-term caveat is the cleanest thing in
either solution: it proves `M̄_μ ≍ L²Tℓ` two-sidedly, proves `M̄ ≪ L²Tℓ`, then
*computes* that the family Cauchy–Schwarz bounds (`0.43ℓ²` vs the lower bound
`ℓ²/4π² ≈ 0.025ℓ²`) are too weak to exclude cancellation — quantifying the
gap rather than waving at it.

**Y's distinctive verified contributions:** the scale diagnosis (C-d) — that
(T2) is *correct at the `tr G̃²` scale* and (T3) mixes the `L² tr G̃²`-scale
error with the `tr G̃²`-scale main term, so the printed `Lℓ/T` is a
conservative overestimate by `L²` — which is the single sharpest diagnostic in
either solution and the one Task 2 confirms; and (C-c), that B.6's
"lattice-tail ≪ ℓ²L(qT)^{−K′}" is geometrically wrong (the nearest omitted
lattice points sit at distance `h = 2π/L` from `I`, envelope mass `≍ Ψ₀`, not
a Gevrey tail at distance ≥ the window length) — a finding X never states.

**Overall Y: B+.** The best diagnosis, one genuine oversight on an explicit
checklist item, and slightly less explicit constants.

### 3. Where X and Y disagree, resolved from the source material

1. **(T2): "misstated" (X) vs "correct at the `tr G̃²` scale, (T3) mixes
   scales" (Y).** *Y is right.* From the brief alone: (5.6) fixes
   `L² tr G̃² = ∬K²νν′`, so E₁, E₂ as defined live at the `L² tr G̃²` (∬)
   scale; Prop. 5.5 + B.3 Step 6 give the archimedean `M̄ ≍ bLTℓ²/2π`; and
   since `L = λℓ`, `λ = 1 − 1/log log q → 1`, we have `LTℓ² ≍ L²Tℓ` — the
   asserted "`≍ L²Tℓ`" is a true statement about `M̄`. The numbers X and Y
   certify are identical; only the diagnosis differs, and Y's mechanism
   (scale mixing) is the correct one. (Confirmed post hoc by the article's own
   text: B.6 defines the E's on the ∬ scale and quotes the main term at the
   trace scale.)
2. **`I′` for E₁: degradation (X, C3) vs "no step changes" (Y, §6.3).**
   *X is right.* Pure lattice geometry, checked above: omitted points inside
   `I′` at distance 0 contribute `≍ 2Ψ₀` each, `≍ D₀/h` of them. Y's blanket
   claim is false for E₁ (harmless for E₂, where Y's reasoning is correct).
3. **`c_B` numerical value: computable (X: 31.3) vs "not determined by the
   brief" (Y).** *X is right*: the brief supplies `ϱ_B` and `I_b` in closed
   form; `‖ϱ_B′‖_∞ = e⁻⁴/I_b` and `‖ϱ_B″‖₁ = 2‖ϱ_B′‖_∞` follow by calculus
   from that data alone. Y's hedge is safe but unnecessary.
4. **No disagreement anywhere in the core:** identical final error bound
   (`L³ℓ²(log L)(log T)`), identical named logs, identical verdict, identical
   treatment of the two growing-weight integrals (both converge with size
   `≪ c_ϱℓ/T`, absorbed by the `c_ϱ/r²` branch alone, Gevrey branch not
   needed), identical region correction, identical `√X`/strip-factor audits.

### 4. Mathematical reliability, overall

Both solutions are reliable on the question asked: their shared core — the
substituted Lemma 5.4 derivation — is correct, independently derived, mutually
confirming, and confirmed by my recomputation at every load-bearing step.
X is the better *certificate* (explicit constants, more complete coverage of
the brief's checklist, the C3 finding). Y is the better *diagnosis* (the scale
analysis that Task 2 needed, the (C-c) catch). Neither contains an error that
touches the verdict. Grades: **X: A−. Y: B+.**

---

## TASK 2 — Adjudication of the article's accounting conflict

The article (v1.9) carries two accountings of the end effects:

- **Accounting A (B.6, repeated in §6 (R2)):** `E₁+E₂ ≪ L³ℓ²·(log-factors)`
  against a main term `≍ L²Tℓ`; ratio `≍ Lℓ/T ≍ ℓ²/T = (log q)^{−ε₀}`.
- **Accounting B (§7 (G1)):** quotes the source's printed
  `|E₁| ≪ L³B² log L`, `|E₂| ≪ L²Ψ₀B·BLl ≪ L³B²l log L`, substitutes
  `B² → ℓ²`, concludes ratio `ℓ log ℓ/T ≍ (log q)^{−1−ε₀} log log q`.

They differ by a factor `ℓ` in the error and `L²` in the main term. The
following is derived from the brief's verbatim source material only.

### 2.1 The correct error bound with B̄(τ)B̄(τ′)

Envelope: (2.17)'s `ψ = min(L, 2/|r|, c_ϱ/(wr²))` (optionally intersected with
the Gevrey branch), `Ψ₀ = 4 + 2 log(c_ϱL/4w) ≍ log L`. (B.6(a)'s literal
envelope, flat `= ‖φ‖₁ ≍ L` on `|r| ≤ 1`, has `Ψ₀ ≍ L` and does *not*
reproduce the accounting; the `2/|r|` branch — free, from `‖φ′‖₁ = 2` — must
be intersected in. Both solvers found this; I confirm it.)

**E₁** (region `I×I`, matched to the lattice span — B.6's ℝ² display is
`(finite) − (+∞)`, hence void; verified via `W_arch ≍ (1/2π)² log²(q|τ|/2π)
→ ∞` on the diagonal against `∫Φ² = 2πbL > 0`):

```
|E₁| ≤ 2L² B̄_I² Σ_{k∉[0,d)} (∫_I ψ(τ−τ_k) dτ)²,   B̄_I² ≤ ¼(ℓ+log4)² ≍ ℓ²/4,
Σ_{k∉[0,d)} (…)² ≤ 10Ψ₀² + 6c_ϱΨ₀/h = 10Ψ₀² + (3/π)c_ϱΨ₀L ≍ c_ϱ L Ψ₀,
⇒  |E₁| ≪ c_ϱ L³ ℓ² Ψ₀  ≍  L³ ℓ² log L.
```

Ψ₀ enters **linearly** (the `Ψ₀²` term is subdominant since `Ψ₀ = o(L)`);
B.6's "quadratically in E₁" is wrong, (G1)'s `log L` is right.

**E₂** (complement of `I×I`):

```
second factor:  F₂ ≤ 2Ψ₀·½(ℓ+log6) + c_ϱ(ℓ+1+log8)/(2T) = Ψ₀ℓ(1+o(1));
first factor:   ∫_{τ∉I} B̄σ ≤ (ℓ+log6)[Ψ₀ + (c_ϱL/2π)(1 + log(2TΨ₀/c_ϱ))]
                              + (c_ϱL/4π)(ℓ+1+log8)
                            = (c_ϱLℓ/2π)(1 + log T + log Ψ₀)(1+o(1));
⇒  |E₂| ≪ c_ϱ L³ ℓ² Ψ₀ (log T + log Ψ₀ + O(1)).
```

The two unbounded-range integrals (the item B.5 declares open) converge with
size `≪ c_ϱℓ/T`: `∫_{2T}^∞ r⁻²(ℓ + log(4r/T))dr = (ℓ + 1 + log 8)/(2T)` —
the growth `log(2+|τ|/T)` costs an additive constant, not a factor, and the
`c_ϱ/r²` branch absorbs it without the stretched exponential.

**The decisive transcription point.** The source's printed factor `l` in
`|E₂| ≪ L³B²l log L` is produced, in its own proof, as `log T` (the display
`≤ 2B(Ψ₀ + c_ϱL log T)`, converted to `l` because in [SOURCE]
`log T = l + log 2π`). In the family, `log T = (2+ε₀) log log q ≍
(2+ε₀) log ℓ`, **not** `ℓ`. Hence, collected, with every logarithm named:

```
E₁+E₂ ≪ c_ϱ L³ ℓ² Ψ₀ (log T + log Ψ₀ + O(1)) ≍ (2+ε₀) L³ ℓ² (log ℓ)²
       [Ψ₀ ≍ log L; log T = (2+ε₀) log log q; log Ψ₀ ≍ log log log q].
```

So **on the error, Accounting A (B.6) is right** — the power is `ℓ²`, with
`(log-factors) = (log L)(log T)` — and **Accounting B's `ℓ³` is an
over-transcription**: mechanically substituting family-`ℓ` for the source's
`l` in a factor that is `log T` in origin overstates the error by
`ℓ/((2+ε₀) log ℓ) ≈ log q/((2+ε₀) log log q)`. (The review's §C-1, read after
I formed this view, correctly diagnosed the scale mismatch but accepted
Accounting B's error bound; the re-derivation shows that half of the conflict
resolves in B.6's favour.)

### 2.2 The correct main-term normalisation

By (5.6), `E₁` and `E₂` are defined on the `∬`-scale (`L² tr G̃²`). The main
term on that scale is `∬_{I×I}K_∞²W = L²M̄`, and from Prop. 5.5's method with
`W_arch = (ℓ²/4π²)(1+O(1/ℓ))` on `I×I` and `∬_{I×I}Φ(τ−τ′)²dτdτ′ =
2πbLT(1+o(1))`:

```
L²M̄ = (b/2π) L³Tℓ² (1+o(1))  ≍  L⁴Tℓ        (archimedean part; the
prime/cross parts satisfy |R| ≪ L²Tℓ by Lemma F(iii)+Cauchy–Schwarz, and the
no-cancellation lower bound is §5.4/(R1) material outside this item).
```

The trace-form `≍ L²Tℓ` is the size of `M̄` itself (`tr G̃²` scale) — a true
statement, since `LTℓ² ≍ L²Tℓ` (`L = λℓ, λ → 1`) — but it is the **wrong
normaliser** for `E₁+E₂` as B.6 defines them. **On the normalisation,
Accounting B (G1) is right** (its `ℓ log ℓ/T` is what the matched `∬`-scale
division gives from its own error bound) **and Accounting A mixes scales**,
dividing the `∬`-scale error by the trace-scale main term — an overstatement
of the ratio by exactly `L²`.

### 2.3 The true final ratio

```
(E₁+E₂)/(L²M̄) ≍ [c_ϱ L³ℓ² Ψ₀ log T] / [(b/2π) L³Tℓ²]
             = (2πc_ϱ/b)·Ψ₀·log T / T
             ≍ (2+ε₀)(log L)(log log q)/T
             = O( (2+ε₀)(log log q)² (log q)^{−(2+ε₀)} )  =  o(1),
```

for every fixed `ε₀ > 0` — indeed with two full powers of `log q` to spare
(it would tolerate `ε₀ = 0`; the strict need for `ε₀ > 0` in the programme
comes from `D₀/T` and the `X < q/2` margin, not from this step). Note the
`ℓ²` cancels between error and main term: the true relative error is purely
logarithmic over `T`.

### 2.4 Verdict on the two accountings

**Neither is right as printed; each is right about the half the other got
wrong.**

| | error bound | main-term normaliser | printed ratio | status |
|---|---|---|---|---|
| B.6 (A) | `L³ℓ²·logs` — **correct** (`logs = (log L)(log T)`) | `L²Tℓ` — **wrong scale** (should be `L²M̄ ≍ L³Tℓ²`) | `Lℓ/T ≍ (log q)^{−ε₀}` | overestimate by `L²`; still o(1) |
| (G1) (B) | `L³ℓ³ log L` — **overstated by `ℓ/log T`** (source's `l` is `log T` in disguise) | matched `∬`-scale — **correct** | `ℓ log ℓ/T ≍ (log q)^{−1−ε₀} log log q` | overestimate by `ℓ/((2+ε₀) log ℓ)`; still o(1) |
| true | `≍ (2+ε₀)L³ℓ²(log ℓ)²` | `L²M̄ = (b/2π)L³Tℓ²` | `≍ (2+ε₀)(log log q)²(log q)^{−(2+ε₀)}` | o(1) for every ε₀ ≥ 0 |

The dangerous cross-reading the review's C-1 warns about (G1's error over
B.6's main term, ratio `(log q)^{1−ε₀} log log q`, fatal for `ε₀ ≤ 1`)
evaporates once the error is corrected: even the scale-mixed comparison with
the true error gives `ℓ²(log ℓ)²/T = (log q)^{−ε₀}(log log q)²= o(1)` for
every `ε₀ > 0`.

**What B.6 should say.** On the `∬`-scale throughout:
`E₁+E₂ ≪ c_ϱ L³ℓ²(log L)(log T) ≍ (2+ε₀)L³ℓ²(log log q)²` against the main
term `∬_{I×I}K_∞²W = L²M̄ ≍ (b/2π)L³Tℓ²`; ratio
`≍ (2+ε₀)(log log q)²(log q)^{−(2+ε₀)} = o(1)` for every `ε₀ > 0`. Four
repairs to its supporting text: (i) `E₁`'s region is `I×I` (the ℝ² display is
`∞ − ∞`); (ii) the envelope must intersect (2.17)'s `2/|r|` and `c_ϱ/r²`
branches (the literal B.6(a) envelope has `Ψ₀ ≍ L` and breaks the
accounting); (iii) the lattice-tail piece is `≍ L³ℓ²Ψ₀`, not
`ℓ²L(qT)^{−K′}` (the nearest omitted lattice points sit at distance
`h = 2π/L`, not at the window length); (iv) `Ψ₀` enters `E₁` linearly, not
quadratically.

**What (G1) should say.** That the matching has been carried out; that the
source's printed `l`-factor in `|E₂| ≪ L³B²l log L` is `log T` in origin and
transcribes to `(2+ε₀) log log q`, not `ℓ`, in the family; the re-derived
bounds `|E₁| ≪ L³B̄_I²Ψ₀`, `|E₂| ≪ L³B̄_I²Ψ₀ log T` with `B̄_I² ≤ 0.229ℓ²`;
and the matched-scale ratio above. Its inference "worst conceivable loss is a
power of `log log q`" is thereby *confirmed* (the certified loss is
`(2+ε₀)(log log q)²`), and its ratio `ℓ log ℓ/T` should be replaced by the
smaller true one.

---

## FINAL VERDICTS

### (i) The Lemma-5.4 majorant matching — my own verdict

**CLOSES.** Lemma 5.4's proof survives the substitution
`|ν(τ)ν(τ′)| ≤ B²  →  |W(τ,τ′)| ≤ B̄(τ)B̄(τ′)` line by line: every
kernel/geometry step is unchanged; every density step survives with
`B → ≈ ℓ/2` on bounded ranges and `B + log⁺ → ≈ ½(ℓ + log(2+|τ|/T))` on the
unbounded range; the two growing-weight envelope integrals converge with size
`≪ c_ϱℓ/T`, absorbed by the `c_ϱ/r²` branch alone; no `√X` or power of `q`
enters any size bound (per-character `√X` appears only inside Fubini
licences); the A.4 strip factor is never incurred. Both blind solutions
derive, and I have re-verified,

```
|E₁| + |E₂| ≪ c_ϱ · L³ ℓ² · Ψ₀ · (log T + log Ψ₀ + O(1))
            ≍ (2+ε₀) · L³ ℓ² (log log q)²,
ratio (matched ∬-scale) ≍ (2+ε₀)(log log q)² (log q)^{−(2+ε₀)} = o(1)
                                                for every fixed ε₀ > 0,
```

with no unnamed logarithm and no surviving positive power of `log q`.
Conditions of the closure (all repairable, all identified identically by both
solvers): the envelope must be (2.17)'s (or its Gevrey intersection), not
B.6(a)'s literal one; `E₁` must be taken on a window matching the lattice span
(`I×I`, or extend the lattice if `I′×I′` is wanted); and the main-term *lower*
bound (no prime-part cancellation in `M̄`) remains (R1)/§5.4 content outside
this item, exactly as the article already frames it.

**This discharges (G1), the article's last open analytic item.** Section 7
should state, in place of the current (G1) paragraph:

> *(G1) The Lemma-5.4 majorant matching — closed.* The source's proof has been
> re-run with `B̄(τ)B̄(τ′)` in place of `B²` (two independent blind
> derivations, agreeing line by line and re-verified). Outcome:
> `|E₁| ≪ L³B̄_I²Ψ₀` and `|E₂| ≪ L³B̄_I²Ψ₀ log T` with `B̄_I² ≤ 0.229ℓ²`,
> `Ψ₀ = 4 + 2 log(c_ϱL/4w) ≍ log L`, and `log T = (2+ε₀) log log q`; the
> source's printed factor `l` in `|E₂| ≪ L³B²l log L` is `log T` in origin
> and must be transcribed as `(2+ε₀) log log q`, not `ℓ`. On the `∬`-scale of
> (5.6) the main term is `L²M̄ ≍ (b/2π)L³Tℓ²`, and the relative error is
> `≍ (2+ε₀)(log log q)²(log q)^{−(2+ε₀)} = o(1)` for every fixed `ε₀ > 0` —
> no positive power of `log q` survives. This supersedes both the
> `Lℓ/T` ratio of B.6 (scale-mixed, conservative by `L²`) and the
> `ℓ log ℓ/T` ratio previously inferred here (error overstated by
> `ℓ/log T`). B.6 is amended accordingly: `E₁` on `I×I` (its ℝ² display is
> divergent), envelope intersected with (2.17), lattice-tail `≍ L³ℓ²Ψ₀`
> rather than `(qT)^{−K′}`, `Ψ₀` linear in `E₁`.

This also resolves the review's C-1 (the two accountings are reconciled: one
scale, one error bound, one ratio) and shrinks M-1's missing budget entry to
`O((log log q)²(log q)^{−(2+ε₀)})`, comfortably inside the display's
`O((log q)^{−1−ε₀})` term.

### (ii) Quality comparison, X vs Y

X and Y agree on the verdict, on every exponent, on all three named
logarithms, and on the two structural corrections (region, envelope) — a
strong mutual confirmation, since their routes and presentations are
independent. X is the more complete certificate: it computes the envelope
constant `c_ϱ ≤ 31.3` explicitly from the brief's own data where Y carries it
symbolically, it answers every checklist bullet of the brief (finding the
genuine `I′`-lattice mismatch that Y's "no step changes" wrongly waves
through), and its honesty apparatus (split confidences, method-vs-truth
distinction in its own weakest step) is the best in the experiment. Y is the
sharper diagnostician: its scale analysis (C-d) — that (T2) is true at the
trace scale and (T3) divides across scales — is the correct resolution of the
accounting conflict, where X certifies the same numbers but half-misdiagnoses
the mechanism; and Y alone catches B.6's geometrically false `(qT)^{−K′}`
lattice-tail claim. Both share one direction-safe slip (understating the
literal-envelope counterfactual by a factor `L`). Net: X is the solution I
would file as the verification of record (A−); Y is the solution I would
quote in the erratum to B.6 (B+); the correct disposition uses X's derivation
with Y's diagnosis.
