# Window hunt: is 0.6725007 the ceiling of our certificate's window functional?

**Status: VERDICT (a) — MT is optimal, and provably so.** Not "no counterexample found":
the functional turns out to be a *strictly convex quadratic* that is **diagonal** in the
cosine basis, so the minimisation is solved outright. No profile can beat
`0.6725007036794116…` / `0.8362503518397058…`, and none came close to trying.

**Script:** `window_hunt.py` · **Log:** `window_hunt.log` · runtime 6 s · no `latex/` edit,
no commit.
**Ground material:** `gevrey-window-functional.md`, `gevrey_window_functional.py`,
`mt_window_constants.py` + `.log`, `latex/family-theorem.tex` Appendix D (`app:mt`) and the
abstract's kernel-class caveat (ll. 144–149).

---

## 1. The functional, stated precisely

The window enters the certificate only through `psi := phi^2` rescaled to unit support,
`psi(s) = phi^2(Ls)`. Appendix D.5 (= v1 (7.1)/(7.3) = AF26 Lemma 5.6 at `lambda = 1`)
carries

```
                int psi^2  +  lambda^2 * int int |s-s'| psi(s) psi(s') ds ds'
m_lambda(psi) = ------------------------------------------------------------ ,
                                 lambda * ( int psi )^2
```

all integrals over `[-1/2, 1/2]`, and `R(psi) := m_1(psi)`. The two certificate constants
are

| | |
|---|---|
| simple on-line | `H(lambda) = 2 - m_lambda(psi)` |
| distinct | `Hd(lambda) = (3 - m_lambda(psi))/2` |

Both are **strictly decreasing in `m`**, so both are maximised by the same `psi`. There is
one optimisation problem, not two, and every table below tracks both constants.

Reference points: `m_lambda(1) = 1/lambda + lambda/3` (flat, → `2/3` and `5/6`), and
`m*(lambda) = (cot th + th)/sqrt2`, `th = lambda/sqrt2` (MT, → `0.6725007…` and
`0.8362504…`).

---

## 2. The constraint set — what is enforced, and what turns out not to matter

Extracted from v1 §7.1 (quoted in the proof of `lem:diag`) and Appendix D.1, which verifies
them item by item for `phi_MT`:

| | constraint on `phi` | as a constraint on `psi = phi^2` | enforced how |
|---|---|---|---|
| H1 | `phi in C^2_c`, even | `psi` even, continuous | by construction of every trial profile |
| H2 | `0 <= phi <= 1` | `0 <= psi <= 1` | **non-binding** — see below |
| H3 | `supp phi = [-L/2, L/2]` | `supp psi = [-1/2,1/2]` | by construction |
| H4 | `phi` nonincreasing in `\|u\|` | `psi` nonincreasing in `\|s\|` | checked on a 401-point half-support grid; violating candidates rejected (`obj_admissible`) |
| H5 | `\|\|phi''\|\|_1, \|\|(phi^2)''\|\|_1 << 1` | bounded-degree trial spaces | trial spaces are 5–10 fixed modes; degree reported |
| H6 | Gevrey-2 ramp `varrho_B`, absolute width `w = 1` | `psi = P * varrho_B((1/2-\|s\|)/w)^2`, `w = 1/L` | **infrastructure, not freedom** — §6 optimises the plateau at fixed ramp |
| H7 | (AF26 Lemma 5.6) `psi > 0` | `psi > 0` | checked on the same grid, `min psi > 1e-6` |

Two of these are inactive, and saying so precisely is half the exercise:

* **H2 is a normalisation.** `m_lambda` is homogeneous of degree 0 in `psi` — numerator and
  denominator are both quadratic — so any bounded `psi` can be rescaled to `max psi = 1` for
  free. Verified over 12 orders of magnitude of scaling (drift `0.0e+00`).
* **The ramp is not a profile choice.** At rescaled width `w = 1/L` it costs `O(1/L)` and
  vanishes in the limit: `4/3 + 0.6429136/L` flat, `m*(1) + 0.704570/L` for MT
  (`gevrey-window-functional.md` §3.2, D.5). The certificate's *limit* is a statement about
  the plateau profile alone.

So the honest domain is

```
C := { psi : [-1/2,1/2] -> R, even, continuous, psi > 0, nonincreasing in |s| }  (mod scaling)
```

and the question is whether `inf_C m_lambda = m*(lambda)`.

**Answer in advance: yes, and the infimum over a strictly larger class is the same** — §4
minimises over all of `L^2(-1/2,1/2)` with `int psi != 0`, using no positivity, no evenness
and no monotonicity, and the minimiser lands inside `C`. Every constraint in the table is
inactive at the optimum. That is the strongest possible form of "the constraints did not
leak".

---

## 3. Control points (mandatory) — ALL PASSED

Five evaluators of `m_lambda` were built, four of them independent of anything in the repo:

* **E1** *identity route.* `int int |u-v| psi psi = 2 S int Psi - 2 int Psi^2`,
  `Psi(u) = int_{-1/2}^u psi`, `S = int psi`. This is the **general** identity; the repo's
  `R_generic` uses the even specialisation `S^2 - 2 int Psi^2`. §1.4 of the log exhibits a
  non-even `psi` where the two differ by `8.3e-2` and E1 agrees with the kernel route — a
  scope note on `gevrey_window_functional.py`'s docstring, not a defect (every `psi` it is
  applied to in the repo is even).
* **E2** *kernel route.* `D(u) = int |u-v| psi(v) dv` computed by splitting at `v = u` into
  two smooth pieces. Uses no identity at all.
* **E3** *cosine route.* Exact diagonalisation (see §4). No quadrature of the kernel.
* **E4** *mpmath*, 40–50 dps.
* **E5** plain weighted double sum on a tensor grid (§8 stress test only; the diagonal kink
  limits it to `~4e-7`, which is stated and handled by differencing against the same
  discrete reference).

### Control (a): the flat profile and the `1/lambda + lambda/3` machinery

| lambda | E1 | E3 | `1/lam + lam/3` | max err |
|---|---|---|---|---|
| 0.60 | 1.866666666666667 | 1.866666666666667 | 1.866666666666667 | 0.0e+00 |
| 0.90 | 1.411111111111111 | 1.411111111111111 | 1.411111111111111 | 0.0e+00 |
| 1.00 | 1.333333333333333 | 1.333333333333333 | 1.333333333333333 | 2.2e-16 |

E2 (kernel route) at `lambda = 1`: `1.333333333333333`, err `2.2e-16`.
`H(1) = 2 - 4/3 = 0.666666666666667` (= 2/3 ✓), `Hd(1) = 0.833333333333333` (= 5/6 ✓).

### Control (b): the MT profile — reproduced to 16 digits, not 6

| evaluator | `R(psi_MT)` | error |
|---|---|---|
| E1 identity | `1.3274992963205883` | `0.0e+00` |
| E2 kernel | `1.3274992963205881` | `2.2e-16` |
| E3 cosine (N = 800) | `1.3274992963472227` | `2.7e-11` (truncation, `O(N^-3)`: the error ratios 7.88 / 7.94 / 7.97 across N = 100→800 are the predicted 8) |
| target `1/2 + 2^-1/2 cot(2^-1/2)` | `1.3274992963205883` | — |

```
2 - R      = 0.672500703679412   vs the article's 0.6725007   ✓ (16 digits)
(3 - R)/2  = 0.836250351839706   vs the article's 0.8362503   ✓ (16 digits)
```

The `lambda`-family closed form `m*(lambda)` reproduced at six values of `lambda`,
`lambda in {0.6, 0.8, 0.9, 0.95, 0.99, 1.0}`: max error `2.7e-11`, and E1 alone is exact to
`1e-15` at every one.

### Control (c): agreement with the repository's own scripts

`gevrey_window_functional.R_generic` on five probe profiles: max `|this - repo| = 6.7e-16`.
`R_gevrey(w)` closed form vs E1 on the same `psi_w` at four widths: max diff `2.2e-16`.
`mt_window_constants.py` re-run from scratch: reproduces `0.672500703679411646` and
`0.836250351839705823` unchanged.

**No control failed. The exploration ran on a functional certified against the repo to
machine precision by two routes and against closed forms by two more.**

---

## 4. The variational route: the problem is exactly solvable

This is the finding that settles the question, so it is stated first and the search results
below are corroboration rather than evidence.

### 4.1 The functional is a Rayleigh-type quotient

`m_1(psi) = <(I+K)psi, psi> / (int psi)^2` with `(Kf)(u) = int |u-v| f(v) dv`. Normalising
`int psi = 1`, stationarity gives `(I+K)psi = const`; differentiating twice
(`(Kf)'' = 2f`) gives `psi'' + 2 psi = 0`, even solution `cos(sqrt2 u)`. **That is only
stationarity** — Appendix D.5 stops there, and the repo's earlier check (`mt_window_constants.py`
§3) tests it with 400 random perturbations. What decides minimum-vs-saddle is the sign of
`I+K` on the mean-zero subspace.

### 4.2 The second variation, computed exactly

In the basis `c_n(u) = cos(n pi (u + 1/2))` (complete and orthogonal on `[-1/2,1/2]`;
`c_0 = 1` and `{c_n}_{n>=1}` spans exactly `{int = 0}`):

```
<K 1, 1>     = 1/3
<K 1, c_n>   = 2/(n pi)^2  (n even),   0  (n odd)
<K c_n, c_m> = -delta_{nm}/(n pi)^2   (+ a constant, annihilated by int c_m = 0)
```

so with `a_0 = int psi = 1` and `psi = 1 + sum_{n>=1} a_n c_n`,

```
m_1(psi) = 4/3 + sum_{n>=1} a_n^2 ( 1/2 - 1/(n pi)^2 )  +  4 sum_{n even} a_n/(n pi)^2 .
```

**The quadratic form is diagonal, and every coefficient `1/2 - 1/(n pi)^2` is positive**
because `n^2 pi^2 >= pi^2 = 9.87 > 2`. The problem is separable: minimise term by term.

Verified numerically to machine precision (log §3.1): the matrix
`<(I+K)c_n, c_m>/||c_n||^2` for `n,m <= 8` is diagonal to `2.5e-16` with diagonal
`1 - 2/(n pi)^2` to `3.3e-16`:

| n | computed | `1 - 2/(n pi)^2` |
|---|---|---|
| 1 | 0.797357632715324 | 0.797357632715 |
| 2 | 0.949339408178831 | 0.949339408179 |
| 3 | 0.977484181412814 | 0.977484181413 |
| … | … | … |

### 4.3 Consequences

**(i) Uniqueness and global optimality.** The restricted spectrum is
`{1 - 2/(n pi)^2 : n >= 1}` ⊂ `[1 - 2/pi^2, 1) = [0.797357632715, 1)`. Strictly positive ⇒
`m_1` is strictly convex on `{int psi = 1}` ⇒ the stationary point `cos(sqrt2 u)` is the
**unique global minimiser over all of `L^2`**, with no positivity, evenness or monotonicity
assumed.

**(ii) A two-sided coercivity certificate.** For every `psi` with `int psi = 1`, writing
`d = psi - psi*`:

```
(1 - 2/pi^2) * ||d||_2^2  <=  m_1(psi) - m*(1)  <=  ||d||_2^2 ,     1 - 2/pi^2 = 0.7973576327
```

i.e. a profile can only *lose*, and it loses at least `0.797 * ||d||^2`. Stress-tested on
4000 random profiles (1286 sign-changing, ~30 % non-even): **both bounds hold, minimum
observed excess `+1.2e-05`** (§8 of the log; the fifth evaluator's `4e-7` quadrature bias is
differenced out and the slack is stated).

**(iii) The minimiser, read off without solving an ODE.** Only even `n` carries a linear
term, so `a_n* = 0` (n odd) and `a_n* = -4/((n pi)^2 - 2)` (n even). Compared against the
cosine coefficients of `cos(sqrt2 u)/(sqrt2 sin(1/sqrt2))`, `n <= 12`: max discrepancy
`2.1e-16`.

**(iv) A closed-form series for the constant.** Substituting the optimum back:

```
min R = 4/3 - sum_{k>=1} 8 / ( (2k pi)^2 ( (2k pi)^2 - 2 ) )  =  1/2 + 2^{-1/2} cot(2^{-1/2}) .
```

Verified by mpmath at 40 dps: difference `0.0` (both `1.32749929632058835426562`). It is
also an exact identity: partial fractions give
`sum = 4 sum_k [1/((2k pi)^2-2) - 1/(2k pi)^2] = (1 - 2^{-1/2} cot 2^{-1/2}) - 1/6`, and
`4/3 - that = 1/2 + 2^{-1/2} cot(2^{-1/2})`, by the cotangent partial-fraction expansion at
`x = 1/(pi sqrt2)`. **This is a second, independent derivation of the MT constant** — no ODE,
no `G'' = 0` trick.

**(v) All `lambda`, not just 1.** The restricted form at general `lambda` is
`(1/lam)||d||^2 - 2 lam ||D||^2` with eigenvalues `(1/lam)(1 - 2 lam^2/(n pi)^2)`, positive
for every `lam < pi/sqrt2 = 2.2214`. So `psi*_lam = cos(sqrt2 lam s)` is the unique global
minimiser for every `lambda in (0,1]` — and, incidentally, for every `lambda` up to
`2.2214`, which covers the whole Part II bandwidth range `(1,2)`.

### 4.4 Two ansatz-free confirmations

| route | discretisation | best `m_1` | error vs MT |
|---|---|---|---|
| Nyström solve of `(I+K)g = 1`, `min = 1/int g` | 160 panels / 1920 nodes | 1.327499227341863 | 6.9e-08 |
| P1 finite elements on the primitive `Psi` | 3200 elements | 1.327499299227941 | 2.9e-09 |

Both converge at their expected rate; the Nyström solution's profile matches
`cos(sqrt2 u)/(sqrt2 sin(1/sqrt2))` pointwise to `6.6e-08`. Neither assumed anything about
the shape of the minimiser.

---

## 5. Exploration — the searches, and what they found

### (i) The `cos^theta` family

`psi_{theta,beta}(u) = (cos(beta u))^theta`, admissible for `beta < pi`; MT is
`(1, sqrt2)`.

| theta (at beta = sqrt2) | `m_1` | `2 - m_1` | excess |
|---|---|---|---|
| 0.75 | 1.327848214972760 | 0.6721518 | +3.5e-04 |
| 0.98 | 1.327501498981043 | 0.6724985 | +2.2e-06 |
| **1.00** | **1.327499296320588** | **0.6725007** | **0** |
| 1.02 | 1.327501493713035 | 0.6724985 | +2.2e-06 |
| 2.00 | 1.332675880084057 | 0.6673241 | +5.2e-03 |

`beta`-scan at `theta = 1` is likewise minimised at `beta = sqrt2` (`beta = 1.4` gives
`+2.6e-06`, `beta = 2` gives `+7.1e-03`). Two-dimensional Nelder–Mead from 12 random starts
converges to `theta = 0.9999991`, `beta = 1.4142139` — i.e. `(1, sqrt2)` to `9.0e-07` and
`3.1e-07` — with best excess `+1.1e-15`.

### (ii) Fourier and Chebyshev perturbations of the MT plateau

`psi = psi_MT + sum_{k=1}^{K} c_k g_k`, `g_k = cos(2 pi k u)` or `T_{2k}(2u)`, `K in {5,8,10}`,
run both **admissible** (H4 + H7 enforced, admissible starts resampled) and **free** (no
shape constraints at all), 16 Nelder–Mead restarts each = 12 configurations, 192 runs.

**Every single configuration returned `m_1 = 1.327499296320588`, excess `+0.0e+00`.** The
perturbed starts converge back to the MT point: median `||c||_inf` at convergence
`9e-08 … 2e-07` across all runs. Nothing anywhere in the trial space is lower.

Numerical Hessian in coefficient space at `c = 0` (`K = 6`, Fourier):

```
gradient          : max |dm/dc| = 2.2e-12                     (stationary ✓)
eigenvalues       : [1.1247347 1.1697500 1.1780862 1.1810038 1.1823543 1.1830879]
exact prediction  : [1.1247347 1.1697500 1.1780862 1.1810038 1.1823543 1.1830879]
max |num - exact| = 1.4e-08
```

The prediction is `(1 - 2/((2k)pi)^2)/(int psi_MT)^2` — §4.2's diagonal theory transported
through `cos(2 pi k u) = (-1)^k c_{2k}` and the scale-invariance normalisation. The numerical
Hessian reproduces it entry by entry, which is a sixth confirmation of the diagonalisation.

### (iii) The variational/eigen route

Done in §4 — it is the *answer*, not one search among several.

---

## 6. Finite `L`: can a plateau profile buy the ramp cost back?

The ceiling is a limit statement. At the article's operating point the ramp is present, so a
separate question is whether some plateau `P` beats MT **at fixed `w = 1/L`**. Family
`psi = P(u) * varrho_B((1/2-|u|)/w)^2` with `P = cos(sqrt2 u)(1 + sum_{k<=4} c_k cos(2 pi k u))`,
optimised by Nelder–Mead (10 restarts per `L`).

| L | MT × ramp `m_1` | optimised `m_1` | gain | `2 - m_1` | `(3-m_1)/2` | rate `(m_1 - m*)·L` |
|---|---|---|---|---|---|---|
| 12.3 | 1.39230788121568 | 1.39056570521635 | +1.74e-03 | 0.6094343 | 0.8047171 | 0.7757 (MT: 0.7971) |
| 20 | 1.36547869442062 | 1.36504172201920 | +4.37e-04 | 0.6349583 | 0.8174791 | 0.7508 (MT: 0.7596) |
| 50 | 1.34201701667015 | 1.34197143041929 | +4.56e-05 | 0.6580286 | 0.8290143 | 0.7236 (MT: 0.7259) |
| 100 | 1.33465046781279 | 1.33464067569863 | +9.79e-06 | 0.6653593 | 0.8326797 | 0.7141 (MT: 0.7151) |
| 1000 | 1.32820491106600 | 1.32820482605192 | +8.50e-08 | 0.6717952 | 0.8358976 | 0.7055 (MT: 0.7056) |

Three things to read off:

1. **Every optimised constant stays strictly below the ceiling**, as §4 requires — the
   largest is `0.6717952 < 0.6725007`. No leak.
2. **The `O(1/L)` rate constant `0.704570` is itself not improvable by the plateau.** The
   gain scales like `~0.08/L^2`: the rate columns converge to the same value. What the
   plateau shaves is the `1/L^2` term, i.e. the ramp's leading cost is structural.
3. **The gain is not free.** A degree-`K` plateau has Cauchy scale `A_K = 2 pi K/(r0 L)`;
   at `K = 4`, `L = 6` that is `5.24` against `A = 1.7678/L = 0.295` for the pure MT profile.
   D.3's geometric series needs `A/9 << 1` and at `L = 6` it does not converge — so the
   `~1e-3` window gain at `L = 12.3` would be paid for in `kappa_MT`, hence `C_varrho`, hence
   the A7 threshold. Not worth it, and recorded here so nobody re-derives it hopefully.

---

## 7. The kernel-class caveat: what this settles and what it does not

The abstract (ll. 144–149) records that AF26's `67.25 %` "carries a kernel-class caveat: the
admissible pair-correlation kernels there are exactly `|what|^2` with `w >= 0`, a restriction
relative to the Montgomery–Taylor class, and the transfer to the full class is recorded in
the source campaign's own account as *not pursued and not checked here*". Appendix D's
Remark leans on the same authority: "Among windows the pair is optimal —
\cite[Lemma 5.6]{AF26}, citing \cite{CCLM17} — so no further profile change can improve it."

**What this note settles.** Our functional is *not* the CCLM17 optimisation. `m_lambda` is an
explicit quadratic functional written down in D.5, and §4 minimises it outright over a class
strictly larger than the admissible one. So:

> **The variant's optimality claim no longer depends on [CCLM17].** Appendix D's Remark can
> be given a self-contained one-paragraph proof: `m_lambda` is diagonal in
> `cos(n pi (s+1/2))` with coefficients `(1/2 - lambda^2/(n pi)^2)/lambda > 0`, hence
> strictly convex, hence `psi*_lambda` is the unique global minimiser. This is a citation
> *removal*, and it also removes the inherited kernel-class caveat from the profile question.

**What this does NOT settle.** The `<= 0.6819` ceiling over "all bandwidth-one certificates"
(AF26 §7.2) is a different object — it varies the *certificate*, not the window profile. Our
result says the remaining `0.0094` gap is provably not reachable by any profile change; D.5's
own sentence ("the remaining 0.0094 is not a window question but a moment question") is
therefore now *proved* on the window side rather than asserted. That is the only upgrade
available here.

**Suggested (optional) edit, not made.** Appendix D's Remark could read: "Among windows the
pair is optimal: `m_lambda` is diagonal in the cosine basis with strictly positive
coefficients (repository, `window-hunt.md`), so `psi*_lambda` is the unique global minimiser
— independently of \cite{CCLM17}, whose kernel class is a different and larger optimisation."
No `latex/` file was touched.

---

## 8. Verdict

**(a) MT appears optimal within the class — upgraded to: MT *is* optimal, provably.**

```
ceiling, simple on-line :  2 - m*(1)      = 0.672500703679411645734379790803
ceiling, distinct       : (3 - m*(1))/2   = 0.836250351839705822867189895402
flat-profile baseline   :  2 - 4/3        = 0.666666666666666666666666666667
permanent gap           :  4/3 - m*(1)    = 0.0058340370127449790677
```

Evidence, in descending order of force:

1. **Exact diagonalisation** of the second variation: spectrum `1 - 2/(n pi)^2`, min
   `0.7973576327 > 0`, verified numerically to `3.3e-16` on the diagonal and `2.5e-16`
   off it. Strict convexity ⇒ unique global minimum over `L^2`, all constraints inactive.
2. **Closed-form series** for the minimum, agreeing with `1/2 + 2^{-1/2} cot(2^{-1/2})` to
   `0.0` at 40 dps, and provable in two lines from the cotangent expansion.
3. **Two ansatz-free numerical solves** (Nyström, P1 FEM) converging to the same constant
   and the same profile.
4. **Two-sided coercivity certificate**, stress-tested on 4000 random profiles including
   sign-changing and non-even ones — no violation, minimum excess `+1.2e-05`.
5. **192 Nelder–Mead runs** over 12 perturbation configurations (Fourier/Chebyshev, 5/8/10
   modes, constrained and unconstrained): best excess `+0.0e+00`, all starts driven back to
   the MT point.
6. **`cos^theta` family**: minimum at `(theta, beta) = (1, sqrt2)` to `9e-07`, best excess
   `+1.1e-15`.

**(b) Nothing beat 0.6725007.** Not by any margin, at any tolerance, in any trial space. The
task's "constraint leak is likelier than a discovery" prior was correct, and the reason is
now structural rather than empirical: the excess is a positive-definite quadratic form, so a
beating profile cannot exist.

**Fable-tier follow-up: NOT warranted.** There is no candidate to verify. The one claim worth
a second pair of eyes is the *positive* one — that Appendix D's Remark can drop its
[CCLM17] citation — and that is a two-line convexity argument already confirmed six ways
here. If it is ever written into `latex/`, the check to run is the diagonalisation identity
`<K c_n, c_m> = -delta_{nm}/(n pi)^2 + const`, which `window_hunt.py` §3.1 verifies to
`2.5e-16`.

### Side observations recorded while checking

* `gevrey_window_functional.R_generic` implements the **even-only** collapsing identity
  (`S^2 - 2 int Psi^2`). It is correct for every use in the repo (all `psi` there are even)
  and the docstring declares evenness, but a future non-even probe would silently get the
  wrong answer — `window_hunt.py` E1 carries the general form `2 S int Psi - 2 int Psi^2`.
  Worth a one-line comment in the repo script if anyone extends it.
* The `O(1/L)` ramp rate constants `0.6429136` (flat) and `0.704570` (MT) are confirmed, and
  are now known to be **profile-independent to leading order**: the plateau can only move the
  `1/L^2` term.
* The convexity holds for every `lambda < pi/sqrt2 = 2.2214`, which covers Part II's
  bandwidth range `(1,2)` — so `H_2(lambda)`'s window question is settled by the same
  argument if it is ever asked.

---

## 9. Reproduction

```bash
cd zeta-explorations
python3 window_hunt.py            # 6 s, no scipy needed, mpmath optional
                                  # aborts on any control-point failure
```

Files added: `window_hunt.py`, `window_hunt.log`, `window-hunt.md`. Nothing else touched; no
commit made.
