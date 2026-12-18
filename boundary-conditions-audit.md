# Boundary-conditions audit — Theorem 1.1 (family-theorem.tex v1.6-draft)

Adversarial edge-case sweep of the *hypothesis regime*, not of the mathematics
of the individual steps (five internal rounds already did the latter). The
question here is where the parameter regime **scrapes**: how large `q` really
has to be, how small/large `eps0` may be, what happens at the `X` vs `q/2`
crossing, at real and small-order characters, and at the window/lattice
geometry.

Method: every threshold below is computed from the article's own definitions
(§1) with the article's own explicit constants — `C_rho = 2e^{9/2}/I_b = 2.561e4`,
`D_0 = (3λ/8)^2(1+eps0/4)^2 l^2`, the off-diagonal rate `8π/(log q)^{eps0}` of
Lemma 4.4 *[18/8: retired — the article now **derives** `16π`; every number
below that consumes this rate is superseded, see §10]*, `H(λ) = 2 − 1/λ − λ/3`.
Scripts: scratchpad `bounds2.py`, `bounds3.py`, `bounds4.py` (reproduced inline
in §7) *[18/8: the scratchpad is gone; the recomputation is now
`boundary_audit_refresh.py` + `.log` in the repository root, which reproduces
every original number as a control before moving it]*. **No tex file was
edited**; §8 proposes wording the article may adopt verbatim.

Notation throughout: `ℓ_q := log q`, `LL := log log q`,
`l = ℓ_q + (2+eps0)LL − log 2π`, `λ = 1 − 1/LL`, `L = λl`, `X = e^L`,
`T = ℓ_q^{2+eps0}`.

---

## 1. The threshold q0(eps0)

### 1.1 The complete list of binding conditions

Collected from every place in §1–§6 + Appendices A/B where a smallness or
positivity is used. Each is solved exactly (largest root; several are
non-monotone in `q` and only the *largest* crossing matters).

| # | condition | where it lives in the tex | why it binds |
|---|---|---|---|
| C1 | `λ(q) > 0`, i.e. `LL > 1`, i.e. `q > e^e = 15.15` | §1 definition of `λ` | `λ ≤ 0` makes `X = e^{λl} ≤ 1`, prime sum empty |
| C2 | `X ≥ 2` | Lemma F, B.1 (`real X ≥ 2`) | below it the Dirichlet polynomial is empty |
| C3 | `L ≥ 4` (article writes `L ≥ 2`) | Lemma 3.3 Step 1 | `a ≥ 1 − 2w/L`; the stated factor `2` needs `a ≥ 1/2` |
| C4 | `d = ⌊LT/2π⌋ ≥ 1`, in practice `≥ 100` | §1 lattice; §4 Riemann sum | `d = 0` ⇒ empty Gram matrix |
| C5 | `X < q/2` | Lemma F hypothesis; B.4; Lemma 4.4 regime remark | kills classes (iii) and `m ≡ −n`; **the whole R2 decoupling** |
| C6 | `D_0 ≤ T` | Lemma 3.3 Step 4 ("for `j ≤ T` and `D_0 ≤ T`") | the three-block split of the shell sum |
| C7 | `D_0/T < 1/6` | implicit in §5 assembly | else `4 − 2N(I')/N(I) − m(λ) ≤ 0` — certificate vacuous |
| C8 | `H(λ(q)) > 0`, i.e. `λ > 3 − √6 = 0.55051` | §5 endgame | else the stated proportion is negative |
| C9 | `θ_0 < 1` with the explicit `C_rho^2 = 6.559e8` | Cor. 3.4 | the article's `≪ l^4` hides `6.6e8` |
| C10 | `16π/(log q)^{eps0} < 1` *[18/8: was `8π`, §10]* | Lemma 4.4 quantified rate | the *slowest* error in the assembly |
| C11 | `l^2/T < 1` | (R2), B.6 (`ratio ≍ Ll/T`) | R2 relative error |
| C12 | `λ ≥ 8/9` | Cor. 3.4's literal `q^{−eps0/9}` | see §1.4 |

### 1.2 The numbers

Largest root of each condition, as `log q` and as `q`:

| condition | eps0 = 0.5 | eps0 = 1 | eps0 = 2 | eps0 = 0.1 |
|---|---|---|---|---|
| C1 `λ>0` | `q > 15.2` | 15.2 | 15.2 | 15.2 |
| C2 `X ≥ 2` | `ℓ_q > 3.28` | 3.21 | 3.11 | 3.34 |
| C3 `L ≥ 4` | `ℓ_q > 6.17` | 5.82 | 5.26 | 6.50 |
| C4 `d ≥ 100` | `ℓ_q > 6.99` | 5.55 | 4.08 | 8.92 |
| C5 `X<q/2` **sharp** | holds for **all** `q ≥ e^3` | all | `ℓ_q > 32.18` | all |
| C5′ `X<q/2` article's sufficient `ℓ_q>(2+eps0)LL^2` | `ℓ_q > 27.40` | 41.81 | 74.19 | 16.51 |
| C6 `D_0 ≤ T` | all | all | all | all |
| C7 `D_0/T < 1/6` | all | all | all | all |
| C8 `H(λ)>0` | `ℓ_q > 9.251` (`q > 1.04e4`) | same | same | same |
| C9 `θ_0 < 1` | `ℓ_q > 832.0` → **q > 10^361** | 390.2 → **10^169** | 177.6 → **10^77** | 4687 → 10^2036 |
| C10 `16π/ℓ_q^{eps0}<1` *[18/8]* | `ℓ_q > 2526.6` → **10^1097** | 50.27 → 10^21.8 | 7.090 → 10^3.08 | 1.03e17 → 10^{4.5e16} |
| ~~C10 with the retired `8π`~~ | ~~631.7 → 10^274~~ | ~~25.13 → 10^11~~ | ~~5.013 → 10^2.2~~ | ~~1.0e14 → 10^{4.4e13}~~ |
| C11 `l^2/T<1` | `ℓ_q > 3.72` | all | all | 28.50 |
| C12 `λ ≥ 8/9` | `ℓ_q > 8103` → 10^3519 | same | same | same |
| **`H_eff > 0`** (= condition A8, all errors in) *[18/8]* | **`ℓ_q > 7729.7`** | **`ℓ_q > 109.18`** | **`ℓ_q > 15.59`** | `ℓ_q > 8.4e18` |
| ~~`H_eff > 0` as computed 16/8 (`8π`, trace charged once)~~ | ~~2103.7~~ | ~~60.69~~ | ~~13.02~~ | ~~9.6e15~~ |

where, *as of 18/8* and in the article's own condition-A8 form (tex line 390),

```
H_eff(q) := H(λ) − 16π ℓ_q^{−eps0} − 4D_0/T − 4l/T − 4q^{−1/2},
```

is the certificate with every error term the article itself quantifies
substituted, and is the honest test "does Theorem 1.1 assert anything at all at
this `q`?" *[18/8: as written on 16/8 this line read
`4 − 2(1 + 2D_0/T) − (1/λ + λ/3) − 8π ℓ_q^{−eps0} − l/T − q^{−1/2}`; the first
three terms are the same thing (`4 − 2 − m(λ) = H(λ)`, `2·2D_0/T = 4D_0/T`), but
the off-diagonal constant is now the derived `16π` and the trace pair
`l/T + q^{−1/2}` is charged four times, like the buffer — see §10.]*

> **Corrected 2026-08-16** (see §1.5). The `H_eff > 0` row as first published
> read `2261 / 77.85 / 20.58`; those roots were produced by an evaluation that
> substituted `ℓ_q^{−1/2}` for the term `q^{−1/2}`. The values above are the
> re-derived ones. The `eps0 = 0.1` root is unmoved (the spurious term is
> `3·10^{−9}` there).
>
> *[18/8: "the values above" now means the **struck-through** 16/8 row —
> `2103.7 / 60.69 / 13.02 / 9.6e15` — which is what this erratum re-derived and
> which `boundary_audit_refresh.py` §1 reproduces exactly as its control. The
> live row above it is the same quantity under the article's current condition
> A8. This erratum is unaffected by either 17/8 correction: it is a statement
> about which term was mis-evaluated, not about the size of the constant in
> front of another one.]*

**Answer — the numerical q0 (excluding C12, which is cosmetic; see §1.4):**

*[Table refreshed 18/8; the 16/8 column is kept alongside, struck through, so
the record still shows what this audit said when the article quoted it.]*

| eps0 | binding condition | **q0** (18/8) | ~~q0 (16/8)~~ |
|---|---|---|---|
| **0.5** | A8 / `H_eff > 0` (driven by C10, the `16π/(log q)^{1/2}` off-diagonal) | **10^3357** (exact `10^3356.95`) | ~~10^914~~ |
| **1** | A7 / `θ_0 < 1` (C9) | **10^170** (exact `10^169.45`) | ~~10^169~~ |
| **2** | A7 (C9) | **10^78** (exact `10^77.14`) | ~~10^77~~ |
| 0.1 | A8 (C10 again) | 10^(3.7·10^18) | ~~10^(4.2·10^15)~~ |

The `eps0 = 1, 2` roots did not move — A7 never touched the off-diagonal
constant. What moved there is only the *quoting convention*: the article rounds
the exact root **up** (a threshold rounded down is a threshold the article does
not have), so `10^169.45 → 10^170` and `10^77.14 → 10^78`, where this audit and
earlier versions of the article wrote `10^169` and `10^77`
(`latex/family-theorem.tex`, Table 2 and the paragraph at lines 432–437).

**Verdict: NEEDS A STATED HYPOTHESIS.** `q0` is large but *not*
astronomically so at `eps0 ≥ 1` — `10^78`–`10^170` is ordinary
analytic-number-theory territory (Skewes-scale, not `10^{10^6}`). At
`eps0 = 0.5` it is `10^3357` *[18/8; was `10^914` under the retired `8π`]*;
only as `eps0 → 0` does it explode. The article
never states any of this: `q0` appears only as an unquantified symbol in
Corollary 1.2 and in the parenthesis "`the threshold q0 genuinely depends on
eps0`" (line 1090). It should be quantified.

### 1.3 The far more expensive threshold: reaching the *constant* 2/3

Separate from validity. Linearising `H` at `λ=1`:

```
2/3 − H(λ(q)) = (2/3)/loglog q + O(1/(loglog q)^2)
```

so the approach to `2/3` is governed by `loglog q` and nothing else — it is
`eps0`-independent:

| target | needs `λ ≥` | needs `loglog q ≥` | needs `q ≥` |
|---|---|---|---|
| `H = 0` (non-vacuous) | 0.55051 | 2.2247 | `10^4.0` |
| `H ≥ 0.50` | 0.81386 | 5.3723 | `10^93.5` |
| `H ≥ 0.6044` (beats Sono) | 0.91768 | 12.147 | `10^81900` |
| `H ≥ 0.60` | 0.91264 | 11.447 | `10^{10^4.6}` |
| `H ≥ 0.65` | 0.97589 | 41.482 | `10^{10^{14.8}}` |
| `H ≥ 0.66` | 0.99015 | 101.49 | `10^{5.2·10^43}` |
| `H ≥ 2/3 − 0.01` | 0.98533 | 68.156 | `10^{10^{29.2}}` |

So: **the theorem is true and non-trivial from `q ≈ 10^914` (eps0=0.5) or
`10^169` (eps0=1) upward, but the number it delivers there is around 0.03–0.4,
not 2/3; the headline constant is only within 0.01 past `q ≈ 10^{10^{29}}`.**
That *is* `10^{10^6}` territory — for the constant, not for the theorem. Sample
trajectory at `eps0 = 1`:

```
log q = 100   λ=0.7829  H(λ)=+0.462  H_eff=−0.048   [16/8 value: +0.203]
log q = 10^3  λ=0.8552  H(λ)=+0.546  H_eff=+0.495   [16/8 value: +0.520]
log q = 10^6  λ=0.9276  H(λ)=+0.613  H_eff=+0.613   [unchanged]
log q = 10^12 λ=0.9638  H(λ)=+0.641  H_eff=+0.641   [unchanged]
(corrected 2026-08-16; the first published version of this block read
 +0.104 / +0.488 / +0.612 / +0.641 — see §1.5. Refreshed 2026-08-18 to the
 article's condition-A8 error list — 16π and the 4× trace charge — see §10.
 The sign change in the top row is the substantive consequence: at
 log q = 100, eps0 = 1 the certificate is now *vacuous*, consistent with the
 A8 root having moved from ℓ_q = 60.7 to ℓ_q = 109.2.)
```

This is not a defect — `2/3 − o(1)` is exactly what is claimed — but a reader
comparing against Dickinson's 38.2 % or Sono's 60.44 % deserves the sentence
"`the crossover into the 60 % range is at loglog q ≈ 12`".

### 1.4 Two constants the article hides inside `≪`

* **`C_rho^2 = 6.559·10^8`.** Corollary 3.4 says "the surviving prefactor
  `C_rho^2 L D_0 log(qT) ≪ l^4`". With the constant restored, `θ_0 < 1`
  requires `2 log C_rho + log L + log D_0 + log log(qT) < λ eps0 l/8`, which is
  condition C9 above and is *the binding condition at eps0 ≥ 1*. Dropping it
  understates `log q0` by a factor ≈ 2. (The assembly actually needs only
  `θ_0 · (1 + ‖Ĝ‖_F) = o(avg N)`, i.e. `θ_0 ≪ √(Tl)`, which is much weaker:
  `ℓ_q > 603` / `273` / `115` for eps0 = 0.5/1/2, i.e. `q > 10^262 / 10^119 /
  10^50`. The article's own literal claim is the stronger `θ_0 ≤ (log q)^{−K}`,
  so C9 is the fair reading.)
* **`λ ≥ 8/9`.** Cor. 3.4 writes `θ_0 ≪ l^4 q^{−eps0/9}` from the exact
  `(qT/2π)^{−λ eps0/8}`. The step `λ/8 ≥ 1/9` requires `λ ≥ 8/9`, i.e.
  `loglog q ≥ 9`, i.e. **`q > 10^3519`** — larger than every other threshold at
  `eps0 ≥ 0.5`. Cosmetic (keep the exponent as `λ eps0/8`, or say "for
  `q ≥ e^{e^9}`"), but as literally written it is the largest single threshold
  in the paper.

### 1.5 Erratum (2026-08-16): the `H_eff` evaluation used `ℓ_q^{−1/2}` for `q^{−1/2}`

*[18/8: the `H_eff` written out below is the pre-17/8 one — `8π`, trace charged
once. Read this section as the 16/8 erratum it is; §10 then moves the same
quantity onto the article's current condition A8. Nothing in the diagnosis
changes.]*

*This section corrects §1.2's `H_eff > 0` row, §1.2's `q0` at `eps0 = 0.5`,
§1.3's sample trajectory and §6.2's bridge threshold. It was written after a
later agent, asked to copy the trajectory into the article, could not reproduce
it (+0.203 against the published +0.104 at `log q = 100`, `eps0 = 1`) and
declined to copy it. The later agent is right; the audit was wrong.*

**Recomputation from first principles.** `H_eff` is `H(λ(q))` minus exactly the
errors the article's admissibility block (condition A8) enumerates:

```
H_eff = H(λ) − 8π ℓ_q^{−eps0} − 4 D_0/T − l/T − q^{−1/2},
H(λ) = 2 − 1/λ − λ/3,    λ = 1 − 1/loglog q,
T = ℓ_q^{2+eps0},  l = log(qT/2π) = ℓ_q + log T − log 2π,
D_0 = (3λ/8)^2 (1+eps0/4)^2 l^2.
```

At `log q = ℓ_q = 100`, `eps0 = 1`, term by term:

```
LL  = log 100                  = 4.6051702
λ   = 1 − 1/LL                 = 0.7828528
H(λ)= 2 − 1/λ − λ/3            = 2 − 1.2773803 − 0.2609509  = +0.4616688
T   = 100^3                    = 1.000000e6
l   = 100 + 13.8155106 − 1.8378771                          = 111.9776335
D_0 = (3·0.7828528/8)^2 · 1.25^2 · 111.9776335^2
    = 0.08618322 · 1.5625 · 12538.99                         = 1688.5165
  8π·100^(−1)                   = 0.2513274      <- off-diagonal (Lemma 4.4)
  4·D_0/T = 4·1.6885e−3         = 0.0067541      <- buffer return N(I'\I)
  l/T     = 111.98/1e6          = 0.0001120      <- (R2) relative error
  q^(−1/2) = e^(−50)            = 1.9e−22        <- prime side (Lemma 4.1)
  ------------------------------------------------
  H_eff = 0.4616688 − 0.2513274 − 0.0067541 − 0.0001120 − 0.0000000
        = +0.2034753
```

**So `+0.203` is right and `+0.104` is wrong.**

**The bug, identified.** The published number is reproduced *exactly* by
replacing the last term `q^{−1/2}` with `ℓ_q^{−1/2} = (log q)^{−1/2}` — i.e.
by evaluating `q^{−1/2}` at `q = log q`. At `log q = 100` that spurious term is
`100^{−1/2} = 0.1`, and `0.4617 − 0.2513 − 0.0068 − 0.0001 − 0.1
= +0.1035` (`+0.104` if one subtracts from the rounded `H = 0.462`, which is
what the published line did). This is not a coincidence of one row — the
substitution reproduces **every** published `H_eff` number and nothing else
does:

| quantity | published (buggy) | recomputed with `ℓ_q^{−1/2}` | correct (`q^{−1/2}`) |
|---|---|---|---|
| trajectory `log q = 100` | +0.104 | +0.1035 | **+0.2035** |
| trajectory `log q = 10^3` | +0.488 | +0.4882 | **+0.5199** |
| trajectory `log q = 10^6` | +0.612 | +0.6117 | **+0.6127** |
| trajectory `log q = 10^12` | +0.641 | +0.6412 | **+0.6412** |
| root, eps0 = 0.5 | `ℓ_q > 2261` | 2261.169 | **2103.730** |
| root, eps0 = 1 | `ℓ_q > 77.85` | 77.8506 | **60.685** |
| root, eps0 = 2 | `ℓ_q > 20.58` | 20.5828 | **13.017** |
| root, eps0 = 0.1 | `ℓ_q > 9.6e15` | 9.62984e15 | 9.62984e15 |

`q^{−1/2}` is of course utterly negligible at every `q` where any of this is
discussed (`e^{−50}` at `log q = 100`); the spurious `(log q)^{−1/2}` is not,
and at `eps0 = 0.5` it is comparable to the whole remaining budget near the
root, which is why the root moved by 7 % in `log q`.

**Consequences.**

1. `q0(0.5)` drops from `10^982` to **`10^914`**, and the bridge's
   `Q > q0^2` from `10^1964` to **`10^1828`**. The *binding* condition at
   `eps0 = 0.5` is still A8 (corrected root `ℓ_q > 2103.7` = `10^913.6`,
   against C9/A7's `ℓ_q > 832` = `10^361`), so the structure of §1.2's answer
   is unchanged — only the number. `10^982` remains a *true* sufficient
   threshold; it is simply not the least one.
2. `q0(1) = 10^169` and `q0(2) = 10^77` are **unchanged**: at those `eps0` the
   binding condition is A7 (`θ_0 < 1`), which never touched `H_eff`. The
   corrected A8 roots there (`10^26.4`, `10^5.7`) are far below A7's.
3. `q0(0.1)` is unchanged to every quoted digit.
4. Nothing in §1.3's *`H(λ(q))`-only* table (`H ≥ 0.5` at `10^93.5`,
   `H ≥ 0.6044` at `10^81900`, `H ≥ 2/3 − 0.01` at `10^{10^{29}}`) is
   affected — those never involved the error terms, which is why the article's
   "what the constant is at accessible `q`" paragraph, which quotes only
   `H(λ(q))`, reproduces exactly and needs no change. Confirmed by direct
   recomputation.
5. The one place the article *did* inherit the bug is the `q0` table of the
   admissibility block (`10^982` at `eps0 = 0.5`) and the bridge line
   (`Q > 10^1964`); both corrected in `latex/family-theorem.tex` on the same
   date.

**Verdict for §1: NEEDS A STATED HYPOTHESIS** (plus two constants to surface).

---

## 2. eps0 extremes

### 2.1 eps0 → 0+ : the window thins, and the D0-buffer nearly eats it

`D_0 ≍ l^2` and `T = ℓ_q^{2+eps0}`, so

```
D_0/T = (3λ/8)^2 (1+eps0/4)^2 (l/ℓ_q)^2 · ℓ_q^{−eps0}
```

At `eps0 = 0` exactly, `ℓ_q^{−eps0} = 1` and `l/ℓ_q → 1`, so

```
lim_{q→∞} D_0/T |_{eps0=0} = (3/8)^2 = 9/64 = 0.140625
```

and the return `I' → I` costs `N(I'\I) ≍ D_0 l`, a **constant** fraction of the
budget rather than `o(Tl)`. The certificate becomes

```
avg s1/avg N ≥ 4 − 2(1 + 2·9/64) − 4/3 = 2 − 9/16 − 4/3 = 0.1042
```

instead of `2/3`. It becomes **vacuous** when `D_0/T ≥ 1/6 = 0.16667`.

> **The buffer constant sits at 84 % of the vacuity threshold.**
> `9/64 = 0.1406` vs `1/6 = 0.1667` — a margin of only 16 %. Nothing in the
> article's design guarantees this: it is an accident of
> `D_0 = (3λ/8)^2(1+eps0/4)^2 l^2`, which came from optimising the *tail*, not
> the *budget*. Had the Gevrey exponent `c_rho` been `1/2` instead of `2/3`
> (giving `(λ/2)^2 = 1/4 > 1/6`) the `eps0 → 0` limit would be vacuous.
> Measured `D_0/T` at eps0 = 0: `0.073 / 0.095 / 0.099 / 0.105 / 0.121 / 0.131`
> at `log q = 10, 30, 100, 10^3, 10^6, 10^12` — monotonically climbing toward
> 0.1406 from below, so the constraint bites only in the limit.

For any fixed `eps0 > 0` the factor `ℓ_q^{−eps0}` saves it and **C6/C7 hold for
every `q ≥ e^3` at every eps0 > 0** (verified over `log q ∈ [3, 10^12]`,
eps0 ∈ [0, 1]). So `l^2 = o(T)` survives `eps0 → 0+` in the sense that it holds
for each fixed positive eps0 — but **not uniformly**: the rate is
`ℓ_q^{−eps0}`, and the theorem does *not* hold at `eps0 = 0`.

### 2.2 eps0 → 0+ : the rate dies, and the stated rate is not the true rate

Two errors compete in `H_eff`:

* the endgame term `2/3 − H(λ(q)) ≈ (2/3)/loglog q` — this is the rate the
  theorem *states*;
* the off-diagonal term `8π/(log q)^{eps0}` — Lemma 4.4's own quantified rate.
  *[18/8: `16π`, derived; and the comparison is against `(2/3)/loglog q`, not
  `1/loglog q`, so the criterion carries `16π·(3/2) = 24π`, not `8π`. Both
  corrections push the crossovers up. The refreshed table is below.]*

`8π/(log q)^{eps0} < 1/loglog q` requires `(log q)^{eps0} > 8π loglog q`:

| eps0 | the *stated* `O(1/loglog q)` becomes the true rate only for | ~~16/8 (criterion `8π`)~~ |
|---|---|---|
| 2 | `log q > 14.13` (`q > 10^6.137`) | ~~6.99 (`10^3`)~~ |
| 1 | `log q > 462.7` (`q > 10^200.961`) | ~~120.4 (`10^52`)~~ |
| 0.5 | `log q > 1.100·10^6` (`q > 10^477769`) | ~~8.06·10^4 (`10^35012`)~~ |
| 0.1 | `log q > 1.65·10^38` (`q > 10^{7.2·10^37}`) | ~~10^12 (`10^{4.3·10^11}`)~~ |

*(18/8 column; the article carries exactly these three roots — `10^6.137`,
`10^200.961`, `10^477768.96`, rounded up — at `latex/family-theorem.tex`
lines 498–508.)*

**The theorem's advertised error term `O(1/loglog q)` is not the binding error
term until `q` exceeds these values.** Below them the true rate is
`O((log q)^{−eps0})`. Asymptotically the article is right (any fixed
`eps0 > 0` beats `1/loglog q` eventually), but the statement
`2/3 − O(1/loglog q)` invites the reading that this is the whole error, and the
implied constant carries a hidden `eps0`-dependence of size `8π·` (crossover).
PLAN line 674 already records "general rate corrected to `O((log q)^{-eps0})`
(8pi/log q only at eps0=1)" — the *theorem statement* has not absorbed that.

Sensitivity note: the `8π` constant is itself an order-of-magnitude estimate
(the `2π` bookkeeping between `Tl` and `avg N` can move it by a factor 2). A
factor-2 change in that constant moves `log q0` by `2^{1/eps0}`: at `eps0=0.5`
that is a factor 4 in `log q0` (`10^914 → 10^3357`, recomputed). **`q0` at small eps0 is not
robust to the constant.**

> *[18/8: this note has been overtaken by events in the most literal way. The
> `2π` bookkeeping was adjudicated on 17/8 in the direction this note names —
> `avg N ≍ Tl/2π`, so `2π·8 = 16π` — and the conditional `10^914 → 10^3357`
> computed here is now the article's actual `q0(0.5)` (tex Table 2). The
> sensitivity claim was correct; it is no longer hypothetical. What remains
> live is the underlying point: `q0` at small `eps0` is governed almost
> entirely by one constant in front of one term.]*

### 2.3 eps0 large

No upper admissibility bound exists, but two things move:

* **`X < q/2` stops being automatic.** The sharp criterion
  `ℓ_q > (2+eps0)LL^2 − (3.145+eps0)LL + 1.838` holds for *every* `q ≥ e^3` iff

  ```
  eps0 < eps0* = 1.50981
  ```

  Above `eps0*` there is a **band of q where X ≥ q/2** and the whole R2
  decoupling (Lemma F) is unavailable:

  | eps0 | band where `X ≥ q/2` |
  |---|---|
  | 1.75 | `log q ∈ [8.382, 24.72]` |
  | 2 | `log q ∈ [7.056, 32.179]` |
  | 3 | `log q ∈ [5.101, 61.170]` |
  | 5 | `log q ∈ [4.001, 126.33]` |

  (Appendix B.4 states the eps0=2 band as `[8,32]`; the correct lower endpoint
  is **7.056**, not 8 — at `log q = 7.5` the criterion already fails. Minor
  numerical correction.)
* **`q0` grows like `exp(C·eps0·(log eps0)^2)`** through C5′ — `log q0 = 27.4 /
  41.8 / 74.2 / 194` at eps0 = 0.5 / 1 / 2 / 5 — but at these eps0 the
  *binding* condition is C9 (`θ_0`), which *shrinks* with eps0. So larger eps0
  is strictly better for `q0` in the range tested: `10^3357 → 10^170 → 10^78`
  going eps0 = 0.5 → 1 → 2 *[18/8; the 16/8 figures were
  `10^914 → 10^169 → 10^77`. The conclusion is unchanged and in fact
  sharpened — the spread across eps0 widened by a further factor 10^2443.]*
* **Part II pressure downward.** Theorem S requires `B > 2 + eps0` (the ZFS
  height exponent must exceed the window height), so every unit of eps0 is paid
  for with a stronger zero-free-strip hypothesis.

### 2.4 Is there an admissible interval, and does the article state it?

There is: **`eps0 ∈ (0, ∞)`, with `eps0 = 0` genuinely excluded** (the
certificate degrades from 2/3 to 0.104), and with the practical sweet spot
around `eps0 ∈ [1, 3]` where `q0` is smallest. The article states
`Fix eps0 > 0` (line 110) and nothing else. It does not state (a) that
`eps0 = 0` is not merely a limit but a genuinely different, near-vacuous
theorem; (b) that the true error rate is `max(1/loglog q, 8π(log q)^{−eps0})`;
(c) that `q0` is non-monotone in eps0 with a minimum around eps0 ≈ 2–3.

**Verdict: NEEDS A STATED HYPOTHESIS.**

---

## 3. The X vs q/2 crossing and case (iv)

### 3.1 The three thresholds are genuinely distinct

| class | non-empty on `[1,X]^2` iff | article's handling |
|---|---|---|
| (i)/(ii) `m ≡ n (q)`, `m≠n` | `X ≥ q + 2` roughly | "empty when X<q/2" ✓ (a fortiori) |
| (iii) `m ≡ −n (q)` | `2X ≥ q`, i.e. `X ≥ q/2` | ✓ correctly uses `q/2`, not `q` |
| (iv) `mn ≡ ±1 (q)` | `X^2 ≥ q − 1`, i.e. `X ≥ √(q−1)` | ✓ live throughout |

Numerically verified at `q = 101, X = 50`: `#{m ≡ −n} = 0`, `#{mn ≡ ±1} = 50`,
and `min mn` over the class excluding `(1,1)` is exactly **100 = q − 1** —
matching Lemma 4.4(iv)(a)'s `mn ≥ q−1` on the nose. The article's use of `q/2`
rather than `q` in Lemma F Step 2 and in the regime remark is **correct and
necessary**, and Lemma F's own commentary says so ("Here is where `X < q/2`, as
opposed to merely `X < q`, is needed").

### 3.2 The transition zone `X ∈ [q/2, q)` — a partial survival the article
does not record

* Lemma F **(i)** (full-family exact identity) needs only `X < q`: Step 2's
  collapse `|m−n| < q ⇒ m = n` is all it uses. **It survives on `[q/2, q)`.**
* Lemma F **(ii)** (parity blocks) needs `X < q/2`: the class `m ≡ −n` becomes
  non-empty at `X ≥ q/2` and the two parity identities acquire an uncontrolled
  `Σ_{m+n≡0} a_m ā_n` term. **It fails on `[q/2, q)`.**
* At `X ≥ q` **both** fail and the R2 decoupling collapses entirely — the C5
  cycle (proof-audit §C5) returns.

So the decoupling has a graded failure the article states as a single
hypothesis. Since (R1)/(R6) consume the *parity-resolved* sums, the effective
hypothesis for the article as written is `X < q/2`; but it is worth recording
that `X < q` suffices for the full-family half.

### 3.3 The inconsistency

Lemma 4.4's statement (lines 985–986) reads:

> "…the standalone `(log qX)^3`-term carried by cases (iii)–(iv) (dominant
> precisely in the endgame regime `X < q`); **uniformity in `T ≥ 1` holds only
> where `X ≥ q` makes the classes live.**"

and its proof closes (lines 1085–1094) with

> "…gives the lemma, uniformly in `λ < 1`, `T ≥ 1`. … at the endgame choice …
> one has `X < q/2` … The lemma is proved uniformly in `λ < 1`, where all four
> cases are live."

Three problems.

1. **`X < q` vs `X < q/2`.** The statement says the endgame regime is `X < q`;
   the regime remark, the §5 uniformity table and Appendix B all say `X < q/2`.
   Same-paragraph inconsistency (harmless, `q/2 ⇒ q`, but it is the *hypothesis*
   of Lemma F, so it should be stated identically).
2. **The `X ≥ q` regime is unreachable from the theorem's window.**
   `X ≥ q ⟺ λ l ≥ ℓ_q ⟺ log(T/2π) ≥ ℓ_q(1−λ)/λ`, i.e.

   ```
   T ≥ 2π · q^{(1−λ)/λ}
   ```

   — a **power of q**. At the endgame `λ = 1 − 1/LL` this is `T ≥ 2π q^{1/(LL−1)}`:
   at `log q = 10^3`, `X ≥ q` requires `T ≥ q^{0.169}`; at `log q = 10^6`,
   `T ≥ q^{0.078}`. The window is `T = (log q)^{2+eps0}`. So the clause
   "uniformity in `T ≥ 1` holds only where `X ≥ q`" describes a regime the
   theorem **never enters, for any admissible λ<1 and any polylog T**. As
   written it reads as a restriction on the lemma's usability precisely where
   the lemma is used.
3. **INCONSISTENCY (scope).** Lemma 4.4's weight hypothesis (the
   `min(T, 2/|log(m/n)|)` and `2/log(mn)` weights) is certified by §6 (R5) out
   of the §5 machinery, whose end-effect step (R2) is decoupled *only* by
   Lemma F, whose hypothesis is `X < q/2`. Therefore **Lemma 4.4's advertised
   uniformity over `T ≥ 1` / `X ≥ q` is not supported by the article's own
   dependency chain**: in the regime it advertises, Lemma F does not apply,
   (R2) reverts to the per-character `B ≈ l + 4√X` bound, and the C5 cycle is
   back. The lemma is true where it is used; the claimed *range* exceeds the
   range in which its inputs are certified.

**Verdict: INCONSISTENCY FOUND** (scope of the uniformity claim vs the
hypothesis of Lemma F). Repair is one sentence — restrict the uniformity claim
to `X < q/2`, or state that outside that range the weights are certified only
by the per-character route.

---

## 4. Character subtleties

### 4.1 Quadratic (real) characters — SAFE, checked step by step

For prime `q` there is exactly one real non-principal character (Legendre). The
worry is that `χ = χ̄` collapses the `χχ̄` and `χχ` products.

* **Orthogonality (Lemma 4.2).** Both identities are *exact finite group
  identities* over the full character group; the real character is one summand
  of each and is already accounted for. `Σ_χ χ(m)χ(n) = φ(q)1_{mn≡1}` holds
  verbatim. **No double count is possible** — the identities are not "per
  character" statements that could be applied twice.
* **Block structure (Lemma 3.1).** For real `χ` the zeros are additionally
  invariant under `ρ ↦ ρ̄`, so off-line zeros form quadruples
  `{ρ, 1−ρ̄, ρ̄, 1−ρ}`. But `{ρ, 1−ρ̄}` sits at ordinate `+γ` and
  `{ρ̄, 1−ρ}` at `−γ`; the window `I ⊂ (T, 2T]` sees only one of them.
  `n_+(Q_χ) ≤ p(χ)` is unaffected. **SAFE.**
* **Tail Step 4's `χ ↔ χ̄` reflection.** For real `χ` the reflection is the
  identity on the character; the argument reduces to the `ζ`-case and `A_0` is
  uniform. **SAFE.**
* **Order 3, 4 characters.** Nothing in §3–§6 uses the order of `χ`; the only
  place order could enter is `χ^2 = χ_0` (order ≤ 2), handled above. **SAFE.**

### 4.2 The one real hole: `m = n` in the same-sign class

Lemma 4.4 declares (lines 971–974):

> "each **same-sign** pair with `mn ≡ ±1 (mod q)`, **`m ≠ n`**, enters with
> weight at most `2π b L · 2/log(mn)`"

and (iv)(a) justifies `mn ≥ q−1` "for `m ≠ n`; `m = n = 1` is excluded by the
off-diagonal restriction".

The "off-diagonal restriction" `m ≠ n` belongs to the **`χχ̄` product**, where
`m = n` *is* the diagonal handled by Lemma 4.3. The **`χχ` product has no
diagonal**: `m` and `n` run independently, so the terms with `m = n` and
`m^2 ≡ ±1 (mod q)` are present in the second moment and are **not covered by
any stated case**.

They are non-empty. Exhaustive search over primes `q < 400` with `m ≤ X < q/2`
a prime power:

```
q=5   m=2   2^2 = 4   ≡ −1 (mod 5)
q=17  m=4   16        ≡ −1 (mod 17)
q=41  m=9   81        ≡ −1 (mod 41)
q=73  m=27  729       ≡ −1 (mod 73)
q=193 m=81  6561      ≡ −1 (mod 193)
q=241 m=64  4096      ≡ −1 (mod 241)
q=257 m=16  256       ≡ −1 (mod 257)
q=313 m=25  625       ≡ −1 (mod 313)
```

(8 instances for `q < 400`; always the `−1` branch, since `m^2 ≡ 1` with
`m < q/2` forces `m = 1`, `Λ(1) = 0`.)

**Quantified damage: nil.** For `X < q/2` each of the ≤ 2 residue classes
`r` with `r^2 ≡ ±1` has at most one representative in `[1,X]`, `mn = m^2 ≥ q−1`
still holds, and the same-sign weight `2/log(m^2)` is bounded. Total
contribution `≪ Σ Λ(m)^2/m · 1/log m ≪ log X = O(log q)`, against a budget
`Tl ≍ (log q)^{3+eps0}` — relative `O((log q)^{−2−eps0})`, three orders below
the dominant `(log qX)^3` term.

> *[18/8: the enumeration above survives verbatim and the article cites it
> (tex lines 1876–1880), but this `O(log q)` figure is superseded. Article finding
> m-10 (17/8) records that it was wrong in both directions at once: it dropped
> the per-pair weight `≪ L` and discarded the `m^2 ≥ q−1` saving. The article
> now carries `≪ L log q/√q ≍ (log q)^2 q^{−1/2}` (tex lines 1861–1875) — a
> larger `log`-power and a `√q` saving. Harmlessness is unaffected under any
> of the three readings; the verdict below stands.]*

**Verdict: NEEDS A STATED HYPOTHESIS** — the statement is wrong as written and
the fix is to replace "`m ≠ n`" by "`(m,n) ≠ (1,1)`" throughout the same-sign
class (which is what `mn ≥ q−1` actually needs, and what the proof actually
proves). No estimate changes.

### 4.3 Small q and the `(q−2)` denominator

| q | `q−2` (non-principal) | even non-principal `(q−3)/2` | odd `(q−1)/2` |
|---|---|---|---|
| 2 | **0** — division by zero | −1 (nonsense) | 0 |
| 3 | 1 | **0** — Lemma F(ii) has `q−3` in a denominator | 1 |
| 5 | 3 | 1 | 2 |
| 7 | 5 | 2 | 3 |

* `q = 2`: `1/(q−2)` is undefined and the family is empty. `q = 3`: the even
  non-principal block is **empty**, so `avg^even` in Lemma F(ii) is `0/0` and
  the `(q−3)`-denominators are `1/0`.
* Lemma F's guard `q ≥ 5` is therefore **necessary and tight**. §1 of the
  article, however, only says "let `q` be prime, `q → ∞`" — the standing
  hypothesis `q ≥ 5` is nowhere in the setup.
* The parity-resolved sum of Lemma 4.2 has error "`+ O(1/q)`" for removing
  `χ_0`; the exact correction is `2/(q−3)` (even block only, since `χ_0` is
  even). At `q = 5` that is `2/2 = 1`, a 100 % correction. Same order, but the
  asymmetry between the parity blocks (`(q−3)/2` vs `(q−1)/2`) is genuine and
  is stated correctly only in Appendix B, not in Lemma 4.2.
* `(φ(q) − 1)/(q−2) = 1` **exactly** for every prime `q ≥ 3` (Lemmas 4.1, 4.3)
  — verified, no small-q failure.

**Verdict: SAFE, with `q ≥ 5` to be promoted from Lemma F to §1.**

---

## 5. Window geometry

### 5.1 Does the buffer swallow the window?

`I = (T, 2T]` has length `T`; `I' = (T − D_0, 2T + D_0]` has length `T + 2D_0`.
`D_0 = (3λ/8)^2(1+eps0/4)^2 l^2`.

| eps0 | `D_0/T` at `log q = 10, 100, 10^3, 10^6, 10^12` |
|---|---|
| 0 | 0.073, 0.099, 0.105, 0.121, **0.131** (→ 9/64 = 0.1406) |
| 0.1 | 0.063, 0.066, 0.056, 0.032, 0.009 |
| 0.5 | 0.035, 0.013, 0.004, 2e−4, 2e−7 |
| 1 | 0.016, 0.002, 2e−4, 2e−7, 2e−13 |
| 2 | 3.06e−3 *[18/8: the 16/8 entry read `3e−4`, a factor-10 slip; the rest of the row reproduces]*, 3e−5, 2e−7, 3e−13, 3e−25 |

**`D_0 < T/2` holds for every `q ≥ e^3` at every `eps0 ≥ 0`** — the buffer never
swallows the window; the small constant `(3/8)^2 = 0.140625` *[18/8: written
`0.1406` on 16/8, i.e. rounded **down**; the article's finding m-4 (17/8) is
exactly this rounding, since `9/64 > 0.14` and a statement "`D_0/T < 0.14`
always" is therefore false in the limit. It is nevertheless true throughout
every reachable range: at `eps0 = 0` the ratio first exceeds `0.14` only at
`log q ≈ 3.2·10^151`.]* does the work. `D_0`
never even reaches `T/5`. The condition `D_0 ≤ T` used implicitly in Lemma 3.3
Step 4 is therefore automatic, but **it is used and never stated** (line 680:
"For `j ≤ T` (and `D_0 ≤ T`)"). The vacuity margin at eps0 = 0 (§2.1) is the
only place this geometry is close to anything.

### 5.2 The Gabor lattice and `d ≥ 1`

`d = ⌊LT/2π⌋`; spacing `h = 2π/L`. Thresholds (largest root):

| eps0 | `d ≥ 1` at | `d ≥ 100` at |
|---|---|---|
| 0.5 | `log q > 3.03` (`q > 21`) | `log q > 6.99` (`q > 1088`) |
| 1 | `log q > 2.90` | `log q > 5.55` (`q > 257`) |
| 2 | `log q > 2.78` | `log q > 4.08` (`q > 59`) |

`d = 0` occurs only at `q` just above `e^e` where `λ ≈ 0` — e.g. `q = 17`,
`eps0 = 0.5`: `λ = 0.0396`, `L = 0.142`, `LT/2π = 0.31`, so **`d = 0` and the
Gram matrix is empty**. Utterly below `q0`, but it means the setup of §1 is
*ill-defined* (not merely weak) for `15 < q < ~30`. Another argument for a
stated `q ≥ q0`.

The Riemann-sum step in Lemma 4.1 Step 2 (`h Σ_k μ_κ(τ_k) = ∫ + O(h μ(2T))`)
needs `d ≫ 1`, comfortably satisfied at `q0`.

### 5.3 `L = λl` versus the window support, and `a = L^{−1}∫φ^2`

`φ` is a flat top on `[−L/2, L/2]` with ramps of width `w = 1` at each end, so
the flat top has length `L − 2` and

```
1 − 2w/L ≤ a ≤ 1.
```

Two scrapes:

* **`L > 2` is required for the window to exist at all** (`L = 2` ⇒ no flat top
  and `a` could be 0 ⇒ `Ĝ_χ = G_χ/(aL^2)` undefined). Threshold: `log q > 3.28 /
  3.21 / 3.11` at eps0 = 0.5/1/2 — again the `q ≈ 20` regime.
* **Lemma 3.3 Step 1 writes "`1 − 2w/L ≤ a ≤ 1` and `L ≥ 2`, so
  `‖Ê_χ‖_1 ≤ 2‖E_χ‖_1/L^2`".** The factor `2` needs `1/a ≤ 2`, i.e.
  `1 − 2/L ≥ 1/2`, i.e. **`L ≥ 4`**, not `L ≥ 2`. At `L = 2` the stated
  inequality is `‖Ê‖ ≤ 2‖E‖/L^2` with `1/a = ∞`. **Off-by-a-factor in a stated
  hypothesis** (thresholds: `log q > 6.17 / 5.82 / 5.26`). Harmless downstream
  (Cor. 3.4 absorbs any fixed factor) but it is a false hypothesis as written.

**Verdict: SAFE with one stated-hypothesis fix (`L ≥ 4`) and one unstated
hypothesis to surface (`D_0 ≤ T`).**

---

## 6. Everything else that scrapes

### 6.1 The 5/6 distinct-zero variant is *strictly more robust*

Certificate: `s1+s2+p ≥ (4 tr Â − N(I') − ‖Â‖_F^2)/2`, so

```
H_dist = (4 − N(I')/N(I) − m(λ))/2,   m(λ) = 1/λ + λ/3
```

* Vacuity at `λ ≤ (9−√69)/2 = 0.34666` (vs `0.55051` for the `2/3` variant), so
  `H_dist > 0` from `log q > 4.62` (`q > 102`) on the λ-side alone.
* Buffer vacuity at `D_0/T ≥ 5/6` (vs `1/6`) — **five times** the headroom, so
  the `eps0 → 0` degradation of §2.1 barely touches it
  (`H_dist(eps0=0, q→∞) = (3 − 2·9/64 − 4/3)/2 = 0.692` vs `5/6`).
* Approach to the constant is twice as fast:
  `5/6 − H_dist ≈ (1/3)/loglog q` vs `2/3 − H ≈ (2/3)/loglog q`.
* Full thresholds (all errors in): `H_dist > 0` at `log q > 1067.2 / 36.90 /
  7.944` for eps0 = 0.5/1/2; `H_dist > 0.80` at `log q > 6.50e6 / 1.001e5 /
  9.27e4`. *[18/8. The 16/8 figures were `282.7 / 19.97 / 6.27` and
  `2.42e6 / 9.65e4 / 9.27e4`; those were computed with `8π` and with the
  buffer only — the trace pair `l/T + q^{−1/2}` was not carried at all in this
  variant. Refreshed to the article's A8 list: `16π` and the trace pair charged
  four times, all inside the halved numerator. `boundary_audit_refresh.py` §8
  reproduces the 16/8 figures exactly under the old model before moving them.]*

So the `5/6` claim is *safer* than the `2/3` claim at every boundary, and its
`q0` is the same only because it inherits C5/C9/C10. **SAFE.**

### 6.2 The bridge corollary's own threshold

Corollary 1.2's proof uses `Q > q0^2` (twice: to clear the threshold on the
support of `W`, and for the `√Q` split to "do double duty"). With §1.2's `q0`:

*[Table refreshed 18/8; 16/8 column struck through.]*

| eps0 | `q0` (18/8) | required `Q` (18/8) | ~~16/8~~ |
|---|---|---|---|
| 0.5 | `10^3357` | **`Q > 10^6714`** (exact `10^6713.91`) | ~~`10^914` → `10^1828`~~ |
| 1 | `10^170` | **`Q > 10^339`** (exact `10^338.89`) | ~~`10^169` → `10^339`~~ |
| 2 | `10^78` | **`Q > 10^155`** (exact `10^154.27`) | ~~`10^77` → `10^154`~~ |

The article now carries exactly these (tex lines 460–470) and additionally
records that the square is needed only by the *unweighted* raw-count form; the
`W`-weighted form needs only `Q > q_0(eps0)` itself, since every modulus in
`supp W ⊂ [1,2]·Q` already exceeds `Q`. The note below — "the corollary says
`for Q > q0^2` without a number" — is therefore **resolved**: the number is in
the article, in both forms.

The corollary says "for `Q > q0^2`" without a number; the number is worth one
line, because the unweighted version's whole `√Q` argument depends on it.

### 6.3 Miscellaneous

* **`X ≥ 2` (Lemma F, B.1).** Threshold `log q > 3.28/3.21/3.11` — same
  `q ≈ 20` regime, below `q0`. SAFE.
* **`(R2)` relative error `l^2/T = (log q)^{−eps0}(l/ℓ_q)^2 < 1`.** Threshold
  `log q > 3.72` at eps0 = 0.5, automatic at eps0 ≥ 1, but `log q > 28.5` at
  eps0 = 0.1. Same slow `(log q)^{−eps0}` rate as everything else. SAFE.
* **Lemma 3.3 Step 3 needs `D ≥ 1` and `D > 9/(16w)`** for the monotonicity of
  `g`; since `D ≥ D_0 ≍ 0.14 l^2 ≥ 1` for `l ≥ 2.7`, automatic. SAFE.
* **`T ≥ 2π`** is used implicitly wherever `(qT/2π)^α ≥ q^α` is invoked
  (Cor. 3.4). `T = ℓ_q^{2+eps0} ≥ 2π` at `log q > 2.09` (eps0 = 0.5). SAFE but
  unstated.
* **Theorem HLS's `T_0 ≥ 1`, `K ≥ 1`** — Appendix C's own remark (iv) records
  that the constant `16` needs the sharp `N−1+δ^{−1}` form and fails for
  `K ≤ 14` with the weak form. Already honestly flagged. SAFE.

---

## 7. INCONSISTENCY register (things to fix, in severity order)

| # | where | what | severity |
|---|---|---|---|
| **I1** | §5 uniformity table, `trace error E_1` row (tex lines 1146–1148) | Justification column reads "divisor-kernel bound is λ-free; loss `q^{λ−1}` polylog (Lean `congruent_prime_moduli_le`)". **`proof-audit.md` §B1 records this exact attribution as an error corrected 15/8** — the divisor kernel and `congruent_prime_moduli_le` belong to **Part II's conductor-averaged trace**, not to Lemma 4.1, which is a character average at fixed prime `q`. Lemma 4.1's own proof gives `E_1 ≪ l/T + q^{−1/2+o(1)} ≍ (log q)^{−1−eps0}`, which is *not* `q^{λ−1}`. **The correction was applied to the audit but not to the tex.** *[18/8: no longer true — the attribution is gone from the tex; neither "divisor kernel" nor `congruent_prime_moduli_le` occurs in `latex/family-theorem.tex` any more. **CLOSED**.]* | ~~**INCONSISTENCY — article vs its own audit**~~ closed |
| **I2** | Lemma 4.4 statement (lines 985–986) vs Appendix B / Lemma F | Uniformity advertised over `T ≥ 1` / `X ≥ q`, where the weight hypothesis is **not** certified (Lemma F needs `X < q/2`). See §3.3. | **INCONSISTENCY — scope** |
| **I3** | Lemma 4.4 statement + (iv)(a) | Same-sign class restricted to `m ≠ n`, leaving `m = n`, `m^2 ≡ ±1 (q)` uncovered; 8 concrete instances for `q < 400`. Contribution `O(log q)` — harmless, statement wrong. See §4.2. | statement defect |
| **I4** | Lemma 3.3 Step 1 (line 618) | "`L ≥ 2`" should be "`L ≥ 4`" for the stated factor 2 (needs `a ≥ 1/2`). | false hypothesis |
| **I5** | Lemma 4.4 statement (line 985) | "endgame regime `X < q`" vs `X < q/2` everywhere else (regime remark line 1088, §5 table line 1152, Appendix B). | wording |
| **I6** | Appendix B.4 (line 1859) | "the criterion holds for all `log q ≥ 3` at `eps0 ∈ {0.1, 1.0}`" is true of the **sharp** criterion but **false of the sufficient criterion stated two lines earlier** (`ℓ_q > (2+eps0)LL^2` fails at `log q = 8` and `16` for eps0 = 0.1, and for all `log q ≤ 41` at eps0 = 1). Ambiguous referent. | wording |
| **I7** | Appendix B.4 (line 1860) | eps0=2 failure band given as `log q ∈ [8,32]`; exact band is **`[7.056, 32.179]`**. | numerical |
| **I8** | Corollary 3.4 (line 751) | `θ_0 ≪ l^4 q^{−eps0/9}` tacitly assumes `λ ≥ 8/9` (i.e. `q > 10^3519`) and drops `C_rho^2 = 6.56·10^8`. | hidden hypothesis + hidden constant |
| **I9** | §1 setup | No standing `q ≥ 5` (needed by Lemma F; `q = 3` makes `q−3 = 0`, `q = 2` makes `q−2 = 0`); no standing `D_0 ≤ T` (used in Lemma 3.3 Step 4). | unstated hypotheses |
| **I10** | Theorem 1.1 statement + prior-work table | Table row said `T ≍ (log q)^{2+eps0}`; §1 fixes `T := (log q)^{2+eps0}` exactly. The `≍` version was precisely escalation item (i) of proof-audit §C4 (T-range robustness). **RESOLVED 17/8:** the T-range audit established robustness for every `(log q)^{2+eps} ≤ T ≤ (log q)^A` (constants/thresholds depending on `(eps, A)`); the article now carries a run-in robustness paragraph before Corollary 1.1, the table row is upgraded to the range form, and the bridge remark's alignment disclaimer is upgraded to a common-window variant. See proof-audit §C4(i) for the three-gate classification. | ~~overclaim by `≍`~~ resolved 17/8 |

**Nothing found that breaks the mathematics.** I1 is a documentation defect
with a real audit trail behind it; I2 is a scope overclaim; I3 is a hole with a
`O(log q)` filling. Everything else is wording, constants or unstated but
satisfied hypotheses.

> **Register status, re-checked against the tex on 18/8.** All ten rows are now
> closed in `latex/family-theorem.tex`; the register is kept as the record of
> what was open on 16/8, not as an open queue.
>
> | # | status 18/8 | where in the tex |
> |---|---|---|
> | I1 | **closed** — attribution removed; no occurrence of the divisor kernel or `congruent_prime_moduli_le` remains | (absent) |
> | I2 | **closed** — an explicit *Scope of the uniformity claim* paragraph now separates the counting bound (uniform in `T ≥ 1`) from the passage to `o(Tl)` (needs the window), states the lemma on `X < q/2`, notes `X ≥ q` forces `T ≥ 2π q^{(1−λ)/λ}` — the audit's own argument — and records that the weight hypothesis comes from (R5)/(5.10), **not** from Lemma F | lines 1719–1745 |
> | I3 | **closed** — the same-sign diagonal is now stated, enumerated and bounded in the lemma itself; `(m,n) ≠ (1,1)` appears at the point where `mn ≥ q−1` is used. The audit's `O(log q)` figure was replaced by `(log q)^2 q^{−1/2}` (see the note in §4.2) | lines 1698–1706, 1832, 1851–1880 |
> | I4 | **closed** — `L ≥ 4` in both the hypothesis (A3) and Lemma 3.3 Step 1 | lines 366, 1166 |
> | I5 | **closed** — "endgame regime `X < q/2`" | line 1716 |
> | I6 | **closed** — the `eps0 ∈ {0.1, 1.0}` sentence now names the band it fails on | line 3244 |
> | I7 | **closed** — the `eps0 = 2` band is quoted as `q > 10^{13.98}`, i.e. `log q > 32.17`, not `[8,32]` | line 402 |
> | I8 | **closed** — A7 carries `C_rho^2 L D_0 log(qT) e^{−λ eps0 l/8} ≤ 1` with `C_rho = 2e^{9/2}/I_b` explicitly, rather than the `q^{−eps0/9}` form that hid `λ ≥ 8/9` | lines 384–388 |
> | I9 | **closed** — `q ≥ 5` is A1 and `D_0 ≤ T` is A6 of the standing table | lines 358–383 |
> | I10 | **closed 17/8** (already recorded in the row above; re-verified 18/8: the article carries the run-in `T`-robustness paragraph and the table row in range form) | lines 552–580 |

---

## 8. Proposed wording — "Explicit admissibility conditions for Theorem 1.1"

The article may adopt the following verbatim. It is written to sit immediately
after the statement of Theorem 1.1, replacing the bare "as `q → ∞`".

> **Status 18/8 — adopted, then overtaken.** The article did adopt this block:
> it is now §1's Table 1 (conditions A1–A8) and Table 2 (binding condition and
> `q_0`), `latex/family-theorem.tex` lines 350–470. Two of its numbers were
> subsequently *derived* rather than estimated (the `8π → 16π` of 17/8) and one
> of its conditions was made internally consistent (A8 charges the trace pair
> four times, like the buffer). **The A8 line and the `q_0` table below are
> corrected in place to what the article carries**, because this is the one
> block written to be quoted verbatim; the superseded values are kept
> struck through. Everything else in §8 stands as written.

> **Admissibility.** Fix `eps0 > 0`. The conclusion of Theorem 1.1 holds for
> every prime `q ≥ q_0(eps0)`, where `q_0(eps0)` is the least prime beyond
> which all of the following hold simultaneously. Write `ℓ = log q`,
> `LL = log log q`, `l = log(qT/2π)`, `λ = 1 − 1/LL`, `L = λl`, `X = e^L`,
> `D_0 = (3λ/8)^2(1+eps0/4)^2 l^2`, `d = ⌊LT/2π⌋`.
>
> | # | condition | role |
> |---|---|---|
> | A1 | `q ≥ 5` | `q = 2, 3` degenerate the family (`q−2 = 0`, resp. an empty even parity block); Lemma F is stated for `q ≥ 5` |
> | A2 | `LL > 1`, so `0 < λ < 1` | the bandwidth is a genuine bandwidth |
> | A3 | `L ≥ 4` | the flat top of `φ` is non-empty and `a = L^{−1}∫φ^2 ≥ 1/2` (Lemma 3.3, Step 1) |
> | A4 | `d ≥ 1` | the Gabor lattice is non-empty |
> | A5 | `λ l < ℓ − log 2`, i.e. `X < q/2`; sufficient: `ℓ > (2+eps0) LL^2` | classes `m ≡ ±n (mod q)` are empty on `[1,X]^2`; hypothesis of Lemma F |
> | A6 | `D_0 ≤ T` | the three-block split of the shell sum (Lemma 3.3, Step 4) |
> | A7 | `C_rho^2 · L · D_0 · log(qT) · e^{−λ eps0 l/8} ≤ 1`, with `C_rho = 2e^{9/2}/I_b` | `θ_0 = o(1)` with the constants of Appendix A restored |
> | A8 | `16π (log q)^{−eps0} + 4D_0/T + 4l/T + 4q^{−1/2} < H(λ(q))` *[18/8; was `8π … + l/T + q^{−1/2}`]* | the assembled error is smaller than the certificate's budget |
>
> Conditions A1–A4 hold for `q ≥ 10^4`; A5 holds for every `q ≥ e^3` when
> `eps0 < 1.5099` and from `q = 10^{13.98}` on when `eps0 = 2`; A7 and A8 are
> the binding ones. Numerically:
>
> | `eps0` | binding condition | `q_0(eps0)` *[18/8]* | ~~16/8~~ |
> |---|---|---|---|
> | 0.5 | A8 (through the `16π(log q)^{−1/2}` off-diagonal term) | `10^{3357}` (`10^{3356.95}`) | ~~`10^{914}`~~ |
> | 1 | A7 (the Gevrey tail with `C_rho^2 = 6.56·10^8`) | `10^{170}` (`10^{169.45}`) | ~~`10^{169}`~~ |
> | 2 | A7 | `10^{78}` (`10^{77.14}`) | ~~`10^{77}`~~ |
> | 0.1 | A8 | `10^{3.7·10^{18}}` | ~~`10^{4.2·10^{15}}`~~ |
>
> **The error term, made explicit.** The `O(1/log log q)` of Theorem 1.1 is the
> endgame term `2/3 − H(λ(q)) = (2/3)/log log q + O((log log q)^{−2})`. The
> full error is
>
> ```
> 2/3 − (avg s_1)/(avg N)  ≤  (2/3)/log log q + 16π (log q)^{−eps0} + O((log q)^{−1−eps0})
> ```
>
> and the second term dominates the first until `(log q)^{eps0} > 24π log log q`,
> i.e. until `q > 10^{7}` (`eps0 = 2`), `10^{201}` (`eps0 = 1`),
> `10^{477769}` (`eps0 = 0.5`). *[18/8: the constant is `16π`, and the criterion
> carries `16π·(3/2) = 24π` because the comparison is against `(2/3)/loglog q`,
> not `1/loglog q` — the 16/8 draft dropped that factor and read `8π` /
> `10^{3}` / `10^{52}` / `10^{35012}`. The article's display and its three
> crossovers now read as corrected here; tex lines 486–508.]* Both terms are `o(1)` for every fixed
> `eps0 > 0`; **at `eps0 = 0` the second is not, and neither is the buffer
> return** `N(I'\setminus I) ≍ D_0 l`, whose ratio to the budget tends to
> `(3/8)^2 = 9/64` rather than to `0`, degrading the certificate from `2/3` to
> `2 − 9/16 − 4/3 = 0.104` and making it vacuous at `9/64 ≥ 1/6`. The
> hypothesis `eps0 > 0` is therefore not cosmetic.
>
> **Rate of approach to the constant.** For orientation: `H(λ(q)) ≥ 0.5`
> requires `log log q ≥ 5.37` (`q ≥ 10^{93.5}`); `H(λ(q)) ≥ 0.6044`, the value
> of Sono's conductor-averaged theorem, requires `log log q ≥ 12.15`
> (`q ≥ 10^{81900}`); `H(λ(q)) ≥ 2/3 − 0.01` requires `log log q ≥ 68.2`
> (`q ≥ 10^{10^{29}}`). The `5/6` distinct-zero variant approaches its constant
> twice as fast, `5/6 − H_dist = (1/3)/log log q + O((log log q)^{−2})`, and is
> vacuous only for `λ ≤ (9−√69)/2 = 0.3467`.
>
> **Corollary 1.2** consequently requires `Q > q_0(eps0)^2` in its unweighted
> raw-count form, i.e. `Q > 10^{6714}`, `10^{339}`, `10^{155}` at
> `eps0 = 0.5, 1, 2`; the `W`-weighted form needs only `Q > q_0(eps0)`, i.e.
> `10^{3357}`, `10^{170}`, `10^{78}`. *[18/8; the 16/8 draft quoted the square
> for both forms and read `10^{1828}` / `10^{339}` / `10^{154}`.]*

Additional one-line repairs proposed (not admissibility, but flagged by the
same sweep):

1. §5 table, `E_1` row: replace the justification by "Lemma 4.1, Step 4:
   `E_1 ≪ l/T + q^{−1/2+o(1)}`, both `λ`-free" and delete the reference to
   the divisor kernel / `congruent_prime_moduli_le` (they belong to Part II —
   see `proof-audit.md` §B1).
2. Lemma 4.4, statement: delete "uniformity in `T ≥ 1` holds only where
   `X ≥ q` makes the classes live" and replace by "the bound is proved for
   `X < q/2`, the regime of Theorem 1.1, where classes (i)–(iii) are empty;
   for `X ≥ q` all four classes are live and the same counting applies, but
   the weight certification of §6 (R2) then loses its freestanding form
   (Appendix B)."
3. Lemma 4.4, statement and (iv)(a): replace "`m ≠ n`" by "`(m,n) ≠ (1,1)`"
   for the same-sign class (`mn ≥ q−1` needs exactly this, and the terms
   `m = n` with `m^2 ≡ −1 (mod q)` — e.g. `q = 17, m = 4` — are otherwise
   uncovered; they contribute `O(log q)`).
4. Lemma 3.3, Step 1: "`L ≥ 2`" → "`L ≥ 4`".
5. Appendix B.4: the eps0 = 2 failure band is `log q ∈ [7.06, 32.18]`, not
   `[8,32]`; and make explicit that the sentence about `eps0 ∈ {0.1, 1.0}`
   refers to `X < q/2` itself, not to the sufficient criterion
   `log q > (2+eps0)(log log q)^2` (which fails at `log q = 8, 16` for
   `eps0 = 0.1`).
6. Corollary 3.4: keep the exponent as `(qT/2π)^{−λ eps0/8}`, or state
   "for `q ≥ e^{e^9}`" alongside the `q^{−eps0/9}` form; and record
   `C_rho^2 = 6.56·10^8` rather than absorbing it in `≪ l^4`.

---

## 9. Verdict summary

| direction | verdict |
|---|---|
| 1. Threshold `q0(eps0)` | **NEEDS A STATED HYPOTHESIS** — `q0 = 10^{3357} / 10^{170} / 10^{78}` at eps0 = 0.5/1/2 *[18/8; 16/8 read `10^{914} / 10^{169} / 10^{77}`]*, the last two still reachable rather than `10^{10^6}`; but the *constant* 2/3 is only within 0.01 past `q ≈ 10^{10^{29}}` (unchanged — no error term enters that table) |
| 2. eps0 extremes | **NEEDS A STATED HYPOTHESIS** — `eps0 > 0` strictly required (at eps0 = 0 the certificate falls from 2/3 to 0.104, vacuous at `D_0/T ≥ 1/6` with only a 16 % margin); no upper bound, but `X < q/2` stops being automatic above `eps0* = 1.5099`; the stated `O(1/loglog q)` is not the binding rate until `q > 10^{477769}` at eps0 = 0.5 *[18/8; 16/8 read `10^{35012}`]* |
| 3. `X` vs `q/2` crossing | **INCONSISTENCY FOUND** — Lemma 4.4 advertises uniformity over `T ≥ 1` / `X ≥ q`, a regime (a) unreachable from the theorem's polylog window (it needs `T ≥ 2π q^{(1−λ)/λ}`) and (b) in which its own weight certification via Lemma F (`X < q/2`) does not apply; plus `X < q` vs `X < q/2` in one paragraph |
| 4. Character subtleties | **SAFE** on quadratic / small-order characters and on all orthogonality identities (exact group identities — no double counting possible); two statement fixes: standing `q ≥ 5`, and the same-sign class must read `(m,n) ≠ (1,1)` rather than `m ≠ n` (8 uncovered instances found for `q < 400`, contribution `O(log q)`) |
| 5. Window geometry | **SAFE** — `D_0/T < 0.14` throughout every reachable range *[18/8: not "always" — the eps0 = 0 limit is `9/64 = 0.140625 > 0.14`, the article's finding m-4; the crossing is at `log q ≈ 3.2·10^151`]*, buffer never swallows the window; `d ≥ 1` and `L > 2` fail only at `q < 30`, far below `q0`; one false hypothesis (`L ≥ 2` should be `L ≥ 4`) and one unstated one (`D_0 ≤ T`) |
| 6. Other scrapes | **SAFE** — the `5/6` variant is strictly more robust at every boundary (vacuity at `D_0/T ≥ 5/6` and `λ ≤ 0.3467`, convergence twice as fast); bridge corollary needs `Q > 10^{6714} / 10^{339} / 10^{155}` unweighted, `Q > 10^{3357} / 10^{170} / 10^{78}` weighted *[18/8; 16/8 read `10^{1828} / 10^{339} / 10^{154}` for both]*; `C_rho^2 = 6.56·10^8` and `λ ≥ 8/9` are the two hidden constants (both unchanged) |

*Audit performed 16/8. Scripts in the session scratchpad (`bounds2.py`,
`bounds3.py`, `bounds4.py`); every threshold above is the largest root of the
stated condition, obtained by a 4·10^5-point log-scan on `log q ∈ [3, 10^60]`
followed by bisection. `experiment-5.4/` untouched; no `.tex` file edited.*

*Refreshed 18/8 against `latex/family-theorem.tex` at v2.4-dev — see §10.
Recomputation: `boundary_audit_refresh.py` (repository root) and its `.log`,
same scan-then-bisect method, which reproduces every 16/8 number as a control
before moving it. Again no `.tex` file edited.*

---

## Addendum 18 Aug 2026 — post-16π and post-A8-factor-4 refresh

*Written against `latex/family-theorem.tex` at v2.4-dev. Two corrections landed
in the article on 17 August, after this audit was written on 16 August, and both
run straight through §1:*

* **(A) `8π → 16π`, and it is now derived rather than estimated** (v19 finding
  M-2). The audit treated the off-diagonal rate as `8π/(log q)^{eps0}` and
  flagged in §2.2 that "the `2π` bookkeeping between `Tl` and `avg N` can move
  it by a factor 2". That bookkeeping was adjudicated: Lemma 4.4's own display
  gives `(log qX)^3 ≈ 8(log q)^3` (since `log qX = (1+λ)log q + O(loglog q) →
  2 log q`), and the certificate consumes that term as a fraction of
  `avg N ≍ Tl/2π`, not of `Tl` — so the rate is `2π·8(log q)^3/(Tl) =
  16π(log q)^{−eps0}(1+o(1))`. `latex/family-theorem.tex` lines 1745–1758 (the
  derivation), 438–443 (the correction notice), 390 (condition A8), 487 (the
  explicit-error display), 1966 (the *Import convention* passage).
* **(B) A8 charges the trace terms four times** (v19 finding m-5). The
  certificate consumes the trace through `4 tr Â_χ/avg N = 4(1 + O(𝒯_q))` with
  `𝒯_q ≪ l/T + q^{−1/2+o(1)}`, exactly as it consumes the buffer through
  `2N_χ(I')/avg N = 2(1 + 2D_0/T)`. The audit — and the article before 17/8 —
  charged the factor on the buffer alone. Condition A8 now reads

  ```
  16π(log q)^{−eps0} + 4D_0/T + 4l/T + 4q^{−1/2} < H(λ(q))
  ```

  (`latex/family-theorem.tex` line 390). The two trace terms are numerically
  negligible at every root, so **no quoted threshold moves because of (B)** —
  only the exact roots, by `+0.05`, `+0.03`, `+0.02` in `log10 q` at
  `eps0 = 0.5, 1, 2`. All of the movement below is (A).

### 10.1 Superseded numbers

Every row is old → new, with the article as reference. Rows marked *unchanged*
are listed because the audit states them and a reader would otherwise have to
re-derive them to know they are safe.

| audit site | quantity | 16/8 | 18/8 | article reference |
|---|---|---|---|---|
| §1.1 | condition C10 | `8π/ℓ_q^{eps0} < 1` | `16π/ℓ_q^{eps0} < 1` | tex 390 |
| §1.2 | C10 roots (`ℓ_q`) | 631.7 / 25.13 / 5.013 / 1.0e14 | **2526.6 / 50.27 / 7.090 / 1.03e17** | — |
| §1.2 | `H_eff` definition | `… − 8π ℓ_q^{−eps0} − l/T − q^{−1/2}` | `… − 16π ℓ_q^{−eps0} − 4l/T − 4q^{−1/2}` | tex 390 |
| §1.2 | A8 roots (`ℓ_q`) | 2103.7 / 60.69 / 13.02 / 9.6e15 | **7729.7 / 109.18 / 15.59 / 8.4e18** | tex 422, 443 |
| §1.2 | `q0` | 10^914 / 10^169 / 10^77 / 10^{4.2e15} | **10^3357 / 10^170 / 10^78 / 10^{3.7e18}** | tex Table 2 (lines 415–429) |
| §1.2 | exact `q0` roots | (not quoted) | **10^3356.95 / 10^169.45 / 10^77.14** | tex 423–427 |
| §1.3 | trajectory `H_eff`, eps0 = 1 | +0.2035 / +0.5199 / +0.6127 / +0.6412 | **−0.0482 / +0.4947 / +0.6127 / +0.6412** | — |
| §2.2 | crossover criterion | `8π loglog q` | **`24π loglog q`** (= `16π·3/2`; the comparison is against `(2/3)/loglog q`) | tex 496–502 |
| §2.2 | crossover roots (`q`) | 10^3 / 10^52 / 10^35012 | **10^7 / 10^201 / 10^477769** (exact `10^6.137`, `10^200.961`, `10^477768.96`) | tex 503–508 |
| §2.3 | `q0` across eps0 | 10^914 → 10^169 → 10^77 | **10^3357 → 10^170 → 10^78** | tex Table 2 |
| §4.2 | same-sign-diagonal contribution | `O(log q)` | **`≍ (log q)^2 q^{−1/2}`** (article finding m-10; wrong in both directions at once — dropped the `≪ L` per-pair weight, discarded the `m^2 ≥ q−1` saving) | tex 1861–1875 |
| §5.1 | `D_0/T` at `eps0 = 2`, `log q = 10` | 3e−4 | **3.06e−3** (factor-10 slip in the audit; rest of the row reproduces) | — |
| §5.1, §9 | the buffer constant | `(3/8)^2 = 0.1406`, "`D_0/T < 0.14` always" | **`9/64 = 0.140625`**; `< 0.14` holds throughout every reachable range but fails in the limit (crossing at `log q ≈ 3.2·10^151`) | tex 404–411 (finding m-4) |
| §6.1 | `H_dist > 0` (`log q`) | 282.7 / 19.97 / 6.27 | **1067.2 / 36.90 / 7.944** | — |
| §6.1 | `H_dist ≥ 0.80` (`log q`) | 2.42e6 / 9.65e4 / 9.27e4 | **6.50e6 / 1.001e5 / 9.27e4** | — |
| §6.2, §8 | bridge `Q` | 10^1828 / 10^339 / 10^154 | **10^6714 / 10^339 / 10^155** unweighted (exact `10^6713.91 / 10^338.89 / 10^154.27`); **10^3357 / 10^170 / 10^78** weighted | tex 460–470 |
| §8 | A8 in the proposed wording | `8π … + 4D_0/T + l/T + q^{−1/2}` | as adopted: `16π … + 4D_0/T + 4l/T + 4q^{−1/2}` | tex 390 |

Two conventions changed with the numbers and account for movement that is *not*
mathematical:

1. **Rounding direction.** The article rounds every quoted threshold **up** — "a
   threshold rounded down is a threshold this article does not have". That alone
   turns this audit's `10^169` / `10^77` into `10^170` / `10^78`; the exact roots
   `10^169.447` and `10^77.136` are unmoved by either correction.
2. **The bridge splits into two forms.** The `W`-weighted Corollary needs only
   `Q > q_0`, since `supp W ⊂ [1,2]` puts every modulus above `Q`; only the
   unweighted raw-count form, which splits at `√Q`, needs `Q > q_0^2`. The
   audit's §6.2 quoted the square for both.

### 10.2 The recomputation

The 16/8 scripts (`bounds2.py`, `bounds3.py`, `bounds4.py`) lived in a session
scratchpad that is gone, so the refresh is a new script, written to the same
method — largest root by a 4·10^5-point log-scan on `log q ∈ [3, 10^60]`
followed by bisection — and to a rule the original did not need: **every 16/8
number is reproduced as a control before it is moved.** It is
`boundary_audit_refresh.py`, output in `boundary_audit_refresh.log`.

Controls (§1 of the log) reproduce the audit's own corrected values exactly:

```
H_eff>0, 8π, trace charged once:
  eps0=0.5   log q > 2103.73      -> 10^913.638      (audit §1.5: 2103.730)
  eps0=1     log q > 60.685       -> 10^26.3552      (audit §1.5: 60.685)
  eps0=2     log q > 13.0174      -> 10^5.6534       (audit §1.5: 13.017)
  eps0=0.1   log q > 9.62984e+15                     (audit §1.5: 9.62984e15)
```

and §9d of the log re-runs the `ℓ_q^{−1/2}`-for-`q^{−1/2}` forensics of §1.5,
returning `+0.1035 / +0.4882 / +0.6117 / +0.6412` — the published-and-buggy
trajectory, digit for digit.

The refreshed roots (§2 and §4 of the log):

```
A8 = 16π(log q)^{-eps0} + 4D0/T + 4l/T + 4q^{-1/2} < H(λ):
  eps0=0.5   log q > 7729.67   ->  q > 10^3356.95
  eps0=1     log q > 109.184   ->  q > 10^47.4179
  eps0=2     log q > 15.5887   ->  q > 10^6.7701
  eps0=0.1   log q > 8.44e+18  ->  q > 10^3.667e+18

q0 = max(A7, A8):
  eps0=0.5 : A7 10^361.318   A8 10^3356.95   -> q0 = 10^3356.95  (A8 binds)
  eps0=1   : A7 10^169.447   A8 10^47.4179   -> q0 = 10^169.447  (A7 binds)
  eps0=2   : A7 10^77.1357   A8 10^6.7701    -> q0 = 10^77.1357  (A7 binds)
  q0^2     : 10^6713.91 / 10^338.894 / 10^154.271
```

which is the article's Table 2 and its bridge line, to the last quoted digit. As
a further check the log also computes the *intermediate* state — `16π` with the
trace charged once, i.e. the article between M-2 and m-5 — giving
`10^3356.90 / 10^47.3926 / 10^6.74653`, so that the m-5 movement is exactly the
`+0.05 / +0.03 / +0.02` the article claims for it.

The one substantive qualitative consequence is in the trajectory of §1.3: at
`eps0 = 1`, `log q = 100`, the certificate is now **negative** (`−0.048` against
the 16/8 value `+0.203`). Nothing is wrong with that — the A8 root at `eps0 = 1`
moved from `ℓ_q = 60.7` to `ℓ_q = 109.2`, and `100 < 109.2` — but the audit's
"sample trajectory" is no longer a trajectory of *valid* values at its top row,
and anyone quoting it should quote the root beside it.

### 10.3 What survives unchanged — verified, not assumed

Each of these was re-run in `boundary_audit_refresh.py` §9 rather than reasoned
about:

* **§1.5's forensics — the `H_eff` erratum — stands entirely.** It is a claim
  about what the 16/8 evaluation did, and both the buggy and the corrected
  evaluations reproduce digit for digit (log §1 and §9d). The `q^{−1/2}`
  substitution finding is unaffected by either 17/8 correction; if anything (B)
  reinforces it, since the article now charges `4q^{−1/2}` and the term is still
  `e^{−50}` at `log q = 100`.
* **§1.3's `H(λ(q))`-only table** — `H = 0` at `loglog q ≥ 2.2247`, `H ≥ 0.50`
  at `10^93.5`, `H ≥ 0.6044` at `10^81900`, `H ≥ 2/3 − 0.01` at `10^{10^29.24}`
  — reproduces exactly. No error term enters it, which is why the article's
  "what the constant is at accessible `q`" paragraph needed no change either.
* **§1.4's two hidden constants.** `C_rho^2 = 6.559e8` gives A7 roots
  `ℓ_q = 831.97 / 390.17 / 177.61 / 4687.4` (audit: 832.0 / 390.2 / 177.6 /
  4687); the weaker `θ_0 ≪ √(Tl)` reading gives `603.13 / 273.28 / 114.93`
  (audit: 603 / 273 / 115); `λ ≥ 8/9` gives `log q > 8103.1 = 10^3519.1`
  (audit: 10^3519). A7 is untouched by both corrections, which is precisely why
  `q0(1)` and `q0(2)` did not move.
* **§2.1's `eps0 → 0` analysis.** `D_0/T` at `eps0 = 0` and
  `log q = 10, 30, 100, 10^3, 10^6, 10^12` returns
  `0.0734 / 0.0952 / 0.0994 / 0.1053 / 0.1210 / 0.1306`, the audit's ladder; the
  limit is `9/64`, vacuity is at `1/6`, and the degraded certificate is
  `2 − 9/16 − 4/3 = 0.10417`. The "84 % of the vacuity threshold" observation is
  a ratio of two constants and is untouched.
* **§2.3's `X < q/2` geometry.** `eps0* = 1.50981` to six figures, and all four
  failure bands reproduce: `[8.383, 24.72]`, `[7.056, 32.17]`, `[5.102, 61.16]`,
  `[4.001, 126.33]`. The article carries the `eps0 = 2` band's upper endpoint as
  `q > 10^{13.98}`, which is `log q > 32.17` — the audit's correction of the
  `[8,32]` in Appendix B.4, adopted.
* **§3 in full — the `X` vs `q/2` crossing.** Class-emptiness thresholds, the
  `q = 101, X = 50` enumeration, the graded failure of Lemma F on `[q/2, q)`,
  and the `T ≥ 2π q^{(1−λ)/λ}` unreachability computation contain no error
  constant. The article has since adopted the unreachability argument verbatim
  (tex 1741–1745), which is the strongest possible confirmation that it survived.
* **§4 in full — the character subtleties.** Orthogonality is an exact finite
  group identity; the real-character, small-order, `q ≥ 5` and `(q−2)`,
  `(q−3)`-denominator analyses are arithmetic at fixed small `q`. The eight
  instances of `m^2 ≡ −1 (mod q)` for `q < 400` are enumerated in the article
  itself, citing this file. Only the *size* of the resulting contribution moved
  (§10.1).
* **§5.1–5.3 — window geometry.** The `D_0/T` table (with the one factor-10 slip
  corrected in place), `d ≥ 1` / `d ≥ 100`, `L ≥ 4`, `a ≥ 1/2`, the `q = 17`,
  `eps0 = 0.5` degeneracy: all `H`- and error-free.
* **§6.1's structural claim** — that the `5/6` distinct-zero variant is strictly
  more robust at every boundary — survives, and the refreshed numbers keep it:
  vacuity at `λ ≤ 0.346688` (vs `0.55051`) and at `D_0/T ≥ 5/6` (vs `1/6`),
  `H_dist(eps0=0, q→∞) = 0.6927` against a vacuity level of `5/6`, and
  convergence twice as fast. Its *thresholds* moved (§10.1) because they carry
  the off-diagonal term.
* **All nine verdicts of §9** are unchanged in kind. Two SAFE rows gained a
  qualifier (row 5's "always") and three rows carry new numbers; no verdict
  flipped.

### 10.4 The `I`-register

All ten rows are closed as of 18/8 — see the status table under §7. **I10 in
particular was already marked resolved 17/8 in the row itself and is confirmed
here**: the article carries the `T`-robustness paragraph before Corollary 1.1
and the prior-work table row in range form (tex 552–580). The register is
retained as a dated record, not as an open queue.

### 10.5 One thing left flagged, not guessed

`PLAN.md` line 1699 records the exact `eps0 = 0.5` root as `10^{3356.90}`, while
`latex/family-theorem.tex` (Table 2) and `WORKLOG.md` record `10^{3356.95}`.
Both are correct for their moment: `10^{3356.90}` is the value after M-2 (`16π`)
but before m-5 (the 4× trace charge), and `10^{3356.95}` is the value after
both, as this refresh confirms independently. The PLAN entry is a
**closed checkbox describing the M-2 work**, so it is arguably right to leave it
at the M-2 value; but a reader scanning for "the exact root" will find two
different numbers in the same repository. Flagging rather than editing, since
the correct resolution (annotate PLAN vs leave it as a historical record) is a
call for the repository owner.
