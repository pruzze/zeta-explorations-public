# Hughes–Rudnick cross-validation

*Independent empirical check of Hughes & Rudnick, "Linear statistics of
low-lying zeros of L-functions", Q. J. Math. **54** (2003) 309–333,
[arXiv:math/0208230](https://arxiv.org/abs/math/0208230), against our
Dirichlet zero data. All new code in `hr_crossval.py`; existing scripts
and `data/zeros_{fam,ext}_q*.npz` untouched. One new data file,
`data/zeros_lowfix.npz` (see §5). 2026-08-15.*

**VERDICT: applicable, and it passes.** Their family is literally ours —
the q−2 non-principal characters mod a prime q — and our raw zero data
covers their regime. Two theorems were tested against 49 moduli
q = 29…1009 (≈ 12 000 characters, ≈ 830 000 zeros) with four admissible
test functions:

* **Theorem 3.1** (mean, unconditional, supp f̂ ⊆ [−2,2]) — verified in
  its sharp finite-q form to **machine precision for every q and every
  test function** (residual/SE = 0.00, max |z| < 0.005 over all 49×4
  cases). The proved error term ⟨W_f^osc⟩_q → 0 is observed decaying at
  q^−0.73 (α = 1) and q^−1.03 (α = 2), i.e. *faster* than the rate
  Hughes–Rudnick prove.
* **Theorem 4.1** (variance, unconditional, supp f̂ ⊆ [−1,1]) — the
  finite-q form (their eq. 4.2) is confirmed at mean z = −0.88 (Fejér)
  and +0.14 (raised cosine), max |z| = 1.9; the bare asymptote
  ∫|u|f̂² du is approached from below (mean z ≈ −1.5 to −2.0), as
  expected at these conductors.

Two by-products, both from the fact that their identity is *exact* and
therefore audits the data (§5): a systematic **gap in the zero
generators** (γ < 0.02 never scanned; 64 zeros recovered), and an
**exceptionally small first zero** — χ₁₅ mod 101 (order 20) has
γ₁ = 5.54 × 10⁻⁵, with |L(½,χ₁₅)| = 1.4008 × 10⁻⁴ against a family
median of 1.05.

---

## 1. Their exact statement

Family: q an odd prime, the **q−2 non-principal characters mod q** (all
primitive, since q is prime). GRH is *not* assumed — they explicitly
allow the γ_{χ,j} to be complex (§1).

**Scaling** (§1). Using the Riemann–von Mangoldt count
(1/(q−2)) Σ_{χ≠χ₀} N(T,χ) ~ (T/2π) log(qT/2πe) for fixed T, they set

> x_{χ,j} := (log q / 2π) · γ_{χ,j}

**Statistic** (§2.2). For a test function f,

> W_f(χ) := Σ_j f( (log q/2π) γ_{χ,j} ),   *the sum over all nontrivial
> zeros of L(s,χ)*

— note **all** nontrivial zeros, both signs of height, not a truncation
to low-lying ones. The decay of f is what localises it: the paper's
title says "low-lying" because f(x_{χ,j}) is negligible unless
|γ| = O(1/log q).

**Test-function class** (Definition 2.1). f is *admissible* if it is
real, even, f̂ is compactly supported, and f(r) ≪ (1+|r|)^{−1−δ} for
some δ > 0. (The bare sinc, f̂ = indicator, is *not* admissible — decay
only |x|^{−1}.)

**Theorem 3.1** (unconditional). *Let f be admissible and assume
supp(f̂) ⊆ [−2,2]. Then as q → ∞,*

> ⟨W_f⟩_q = ∫_{−∞}^{∞} f(x) dx + O(1/log q),  ⟨·⟩_q = (1/(q−2)) Σ_{χ≠χ₀}

The support range 2 is reached via Brun–Titchmarsh (their §3 shows the
naive "primes → integers" bound gives α < 2, Brun–Titchmarsh upgrades it
to α ≤ 2). This is the unitary/GUE one-level density: f̂ integrated
against the density 1, i.e. the *flat* density.

**Theorem 4.1** (unconditional). *Let f be admissible and assume
supp f̂ ⊆ [−1,1]. Then Var_χ(W_f) → σ(f)² = ∫_{−1}^{1} |u| f̂(u)² du.*

**Theorem 5.1**: for supp f̂ ⊂ (−2/m, 2/m) the first m moments are
Gaussian ("mock-Gaussian"). Not tested here.

**§8 is the only conditional part** — Theorems 8.1/8.3 on small first
zeros assume GRH, purely to guarantee the γ are real.

**Explicit formula** used (their 2.1), with a(χ) = 0/1 for χ even/odd:

> Σ_j h(γ_{j,χ}) = (1/2π) ∫ h(r) (log q + G_χ(r)) dr
>                 − Σ_n (Λ(n)/√n) g(log n) (χ(n) + χ̄(n))

with g the Fourier transform of h, and log q + G_χ(r) = log(q/π) +
Re ψ(¼ + a(χ)/2 + ir/2) — asymptotically the RvM density
log(q|r|/2π). Decomposing W_f = W̄_f + W_f^osc gives

> ⟨W_f^osc⟩_q = −(2/log q) Σ_n (Λ(n)/√n) f̂(log n/log q) ⟨χ(n)⟩_q,
> ⟨χ(n)⟩_q = 1 (n ≡ 1 mod q), 0 (q | n), −1/(q−2) otherwise,

a **finite** sum (n ≤ q^α). Theorem 3.1 *is* the claim that this → 0.

## 2. Applicability: honest verdict

The task framing anticipated a mismatch — that our windows sit at height
T = (log q)^{2+ε} while H–R live at |γ| = O(1/log q). That is true of
the **Fejér/CLLR line of work** in this repo (`fejer_check.py`,
`fejer_deficit_calc.py`) which windows to γ ∈ (18,47) — emphatically not
the H–R regime. But it is **not** true of the underlying data:

`data/zeros_fam_q*.npz` and `data/zeros_ext_q*.npz` store **all** zeros
with 0 < γ < 66 for **all** q−2 characters, for 49 primes 29 ≤ q ≤ 1009.
The low-lying zeros are present — first zeros run from γ ≈ 5×10⁻⁵ up to
≈ 3.4. So Theorems 3.1 and 4.1 are directly testable. Two bridges are
needed, both exact:

**(i) Negative heights.** H–R sum over both signs; we store γ > 0 only.
Since L(s,χ̄) = conj(L(s̄,χ)), the negative-height zeros of χ are the
reflections of the positive-height zeros of χ̄, so (f even)

> W_f(χ) = S(χ) + S(χ̄),  S(χ) = Σ_{γ>0} f(γ log q/2π).

With χ_j(n) = e(j·ind(n)/(q−1)), the conjugate of χ_j is χ_{q−1−j}.
Consequence worth flagging: **W_f(χ) = W_f(χ̄) identically**, so the q−2
values come in identical pairs; bootstrap resampling must be over
conjugate *classes*, else the SE is understated by √2. (For the mean
alone the pairing is not even needed: χ ↦ χ̄ permutes the family, so
⟨W_f⟩_q = 2⟨S⟩_q.)

**(ii) Truncation at γ < 66.** Handled by comparing like with like — the
archimedean main term is integrated over the same range. The discarded
mass is reported per q (column `svans`); it is ≤ 0.6 % of ∫f at q = 29
and ≤ 0.2 % at q = 1009.

**What is worth testing at these q.** The bare asymptote ∫f dx is a poor
target here: log log q / log q = 0.28 at q = 1009, so ⟨W_f⟩ is 45–86 %
below ∫f dx and a naked comparison would be uninformative. The sharp
statement is the finite-q decomposition, so we measure three things
separately:

* (a) measured − archimedean **=** computed prime side (identity test —
  this audits the *data*, and is exact),
* (b) prime side → 0 (this is **Theorem 3.1's actual content**),
* (c) measured → ∫f dx at rate 1/log q (the asymptote).

## 3. What was tested

Four admissible test functions (`hr_crossval.py`):

| name | f̂(u) | f(x) | supp | ∫f |
|---|---|---|---|---|
| `fejer-a1` | (1−\|u\|)₊ | sin²(πx)/(πx)² | [−1,1] | 1 |
| `rcos-a1` | cos²(πu/2) on [−1,1] | sin(2πx)/(2πx(1−4x²)) | [−1,1] | 1 |
| `fejer-a2` | ½(1−\|u\|/2)₊ | sin²(2πx)/(2πx)² | [−2,2] | ½ |
| `rcos-a2` | cos²(πu/4) on [−2,2] | sin(4πx)/(2πx(1−16x²)) | [−2,2] | 1 |

The raised-cosine pair is a genuinely different probe: f̂ is C¹ with
f̂′(±α) = 0, f decays like |x|^{−3}, and **f is not non-negative** —
unlike Fejér it is not a positive-definite kernel, so it tests the
theorem rather than a positivity artifact. `*-a2` sits exactly at the
boundary of the unconditional support range.

Errors: 4000-resample bootstrap over conjugate classes.

### Census (sanity)

Observed zeros per character in (0,66) vs the archimedean count
∫₀⁶⁶ ρ_a(r) dr, averaged over the family's parity mix:

| q | #χ | N_obs | N_arch | obs/arch |
|---|---|---|---|---|
| 29 | 27 | 49.593 | 49.575 | 1.00036 |
| 101 | 99 | 62.677 | 62.679 | 0.99997 |
| 307 | 305 | 74.315 | 74.356 | 0.99945 |
| 503 | 501 | 79.523 | 79.542 | 0.99976 |
| 1009 | 1007 | 86.825 | 86.854 | 0.99967 |

### Theorem 3.1 — `fejer-a1` (supp f̂ ⊆ [−1,1], ∫f = 1)

| q | ⟨W_f⟩ meas | ±boot | archimedean | meas−arch | prime side | resid/SE | tail |
|---|---|---|---|---|---|---|---|
| 29 | 0.29959 | 0.07464 | 0.24254 | 0.05706 | 0.05705 | 0.00 | 0.00558 |
| 61 | 0.36896 | 0.06218 | 0.33598 | 0.03299 | 0.03299 | −0.00 | 0.00416 |
| 101 | 0.41038 | 0.05235 | 0.38758 | 0.02280 | 0.02280 | −0.00 | 0.00352 |
| 199 | 0.45971 | 0.03770 | 0.44577 | 0.01394 | 0.01394 | −0.00 | 0.00290 |
| 307 | 0.48779 | 0.03043 | 0.47760 | 0.01019 | 0.01019 | −0.00 | 0.00261 |
| 503 | 0.51690 | 0.02456 | 0.50975 | 0.00714 | 0.00715 | −0.00 | 0.00233 |
| 701 | 0.53491 | 0.02128 | 0.52928 | 0.00564 | 0.00564 | −0.00 | 0.00217 |
| 1009 | 0.55336 | 0.01750 | 0.54901 | 0.00435 | 0.00435 | −0.00 | 0.00202 |

### Theorem 3.1 — summary over all 49 q × 4 test functions

| f | identity resid/SE (mean, sd, max) | max\|⟨W^osc⟩_q\| | observed decay | H–R proved bound | (meas−∫f)·log q |
|---|---|---|---|---|---|
| `fejer-a1` | −0.00, 0.00, 0.00 | 5.70e−2 | q^−0.726 | q^−0.50/log q | −2.811 ± 0.144 |
| `rcos-a1` | −0.00, 0.00, 0.00 | 5.07e−2 | q^−0.755 | q^−0.50/log q | −2.993 ± 0.143 |
| `fejer-a2` | −0.00, 0.00, 0.00 | 6.34e−2 | q^−1.029 | q^+0.00/log q | −1.538 ± 0.102 |
| `rcos-a2` | −0.00, 0.00, 0.00 | 1.29e−1 | q^−0.797 | q^+0.00/log q | −3.241 ± 0.187 |

Readings:

* **(a) exact.** The explicit-formula identity holds to well under 0.005
  bootstrap SE in every one of the 196 cases. This is a strong joint
  validation of the zero data, the parity bookkeeping, the χ ↔ χ̄
  reflection, and the arithmetic of ⟨χ(n)⟩_q.
* **(b) Theorem 3.1 confirmed, and the proved bound is not sharp.** At
  α = 1 the proof gives q^{−1/2}/log q; measured q^{−0.726}. At α = 2 the
  proof gives only 1/log q (barely vanishing); measured q^{−1.03}. The
  α = 2 case is where the arithmetic actually bites — prime powers
  n ≡ 1 mod q with n ≤ q² enter with weight +1 and can cancel the smooth
  −1/(q−2) term almost exactly (q = 503: ⟨W^osc⟩ = −5×10⁻⁵).
* **(c) the rate is right.** (meas − ∫f)·log q is constant to ±5 % across
  a factor 35 in q — the O(1/log q) of Theorem 3.1, with a large
  negative constant (≈ −log π + ⟨ψ(¼+a/2)⟩ ≈ −3.8 plus a slowly
  drifting tail term). At q = 1009 the asymptote alone is still 45 %
  off; the theorem's error term dominates the whole range we can reach.

### Theorem 4.1 — variance, `rcos-a1` (asymptote ∫|u|f̂² du = 0.172358)

| q | Var meas | ±boot | Var eq.(4.2) | asympt | (m−4.2)/SE | (m−as)/SE |
|---|---|---|---|---|---|---|
| 29 | 0.09949 | 0.03147 | 0.13909 | 0.17236 | −1.26 | −2.32 |
| 101 | 0.14643 | 0.01660 | 0.15188 | 0.17236 | −0.33 | −1.56 |
| 199 | 0.15016 | 0.01308 | 0.14634 | 0.17236 | +0.29 | −1.70 |
| 307 | 0.15568 | 0.01279 | 0.14788 | 0.17236 | +0.61 | −1.30 |
| 503 | 0.16334 | 0.01070 | 0.15240 | 0.17236 | +1.02 | −0.84 |
| 701 | 0.16788 | 0.00952 | 0.15548 | 0.17236 | +1.30 | −0.47 |
| 1009 | 0.16374 | 0.00718 | 0.15023 | 0.17236 | +1.88 | −1.20 |

"eq. (4.2)" is H–R's finite-q form evaluated exactly:
Var ≈ (2/(log q)²)[ Σ_{2≤n<q} Λ(n)²/n f̂(log n/log q)²
+ Σ_{2≤n<q} Λ(n)Λ(n̄)/√(n n̄) f̂(log n/log q) f̂(log n̄/log q) ], n̄ = n^{−1} mod q.

| f | vs eq.(4.2) | vs asymptote |
|---|---|---|
| `fejer-a1` (asympt 1/6) | mean z −0.88, sd 0.42, max 1.84 | mean z −1.95, sd 0.44, max 2.79 |
| `rcos-a1` (asympt 0.17236) | mean z +0.14, sd 0.56, max 1.88 | mean z −1.45, sd 0.34, max 2.32 |

Theorem 4.1's finite-q form is confirmed. The asymptote is approached
**from below** and is still ~1.5σ away at q = 1009 — expected, since the
approach is O(1/log q) on a quantity of size 1/6. A caveat we do not
hide: the γ < 66 truncation removes some of the fluctuation and biases
the measured variance slightly low, which is the likely source of the
residual negative bias for `fejer-a1`.

## 4. Conclusion

Hughes–Rudnick's unconditional one-level-density theorem for the
Dirichlet family mod prime q is **applicable to our data and is
empirically confirmed**, in two independent forms (mean and variance),
with four admissible test functions including two at the boundary of the
unconditional support range and two that are not positive-definite
kernels. Nothing was forced: the one place a comparison would have been
illegitimate — the (18,47) window used by the Fejér work — was not used;
the raw zero files were.

The check cuts both ways. Because the explicit formula is an *identity*,
agreement at the 10⁻⁵ level is simultaneously a validation of H–R's
bookkeeping and of our zero pipeline; disagreement localises data
defects to the individual zero, which is exactly what happened (§5).

## 5. Two by-products

**(i) A systematic gap in the zero generators.** Both generators
(`dirichlet_family.py`, `fejer_deficit_calc.generate_zeros`) lay their
t-grid as `np.arange(0.02, 66, 0.04)`. Zeros with **0 < γ < 0.02 were
therefore never scanned.** The defect is invisible in the census (0.03 %
of zeros) and invisible in any statistic windowed at height ≥ 18, but
the H–R identity detected it immediately and *quantitatively*: the
residual came out as exactly −2k·f(0)/(q−2) for an integer k,
**independent of test function** (k = 1,1,4,5,12 at q = 101,307,503,701,1009;
the rcos-a2 residual doubled precisely because f(0) = 2 there). That
signature — test-function-independent, integer-quantised — is a missing
zero at x ≈ 0 and nothing else.

`hr_crossval.lowscan()` rescans (0, 0.02) with the same engine on a grid
that is log-spaced near the origin, and recovers **64 zeros across 29 of
the 49 moduli** (`data/zeros_lowfix.npz`). The count matches the
archimedean expectation (≈ 61 predicted vs 64 found; q = 1009: 9.99
predicted, 12 found). With them restored the identity residual is 0.00
for every q and every test function. *Existing data files are
untouched;* the fix is a separate overlay file that only `hr_crossval.py`
reads. Any future statistic that reaches down to γ ≈ 0 must load it.

**(ii) An exceptionally small first zero at q = 101.** The last
un-explained residual pointed at a single conjugate pair. It is
**χ₁₅ and χ₈₅ mod 101** (primitive root 2, character order 20):

> |L(½, χ₁₅)| = 1.40075 × 10⁻⁴  (mpmath, 30 dps; family median 1.05)

with |L(½+it,χ₁₅)| growing linearly off the central point, locating a
zero at **γ₁ = 5.543 × 10⁻⁵**, i.e. x₁ = γ₁ log q/2π ≈ 4 × 10⁻⁵ — five
orders of magnitude below the mean spacing. This is precisely the
phenomenon Hughes–Rudnick's §8 is about (Theorem 8.1/8.3: infinitely
many, and a positive proportion of, small first zeros), showing up
unbidden in a 99-character sample. It is a near-vanishing, not a
vanishing: at 30 digits |L(½,χ₁₅)| is comfortably nonzero.

## 6. Reproducing

```bash
python3 hr_crossval.py      # ~2 min; writes data/zeros_lowfix.npz on first run
```

Prints the census, Theorem 3.1 tables for all four test functions, and
Theorem 4.1 tables for the two with supp f̂ ⊆ [−1,1]. No dependencies
beyond numpy (complex digamma is implemented in-file; mpmath only for
the §5(ii) spot-check).
