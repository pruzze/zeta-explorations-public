# Adversarial verification of `window-hunt.md`

**Status: PROOF SURVIVES.** Attacked on all seven fronts; every load-bearing claim
is CONFIRMED, two peripheral wordings are CORRECTED (neither affects the
mathematics). Default stance was refutation; the mathematics forced concession.

**Verifier stance:** adversarial. Nothing from `window_hunt.py` was trusted; the
diagonalization, the linear term, the cotangent identity and the minimiser were
re-derived **by hand** (derivations below) and re-verified by **sympy exact symbolic
integration** — a route the exploration never used — plus mpmath at 60 dps.
**Script:** `window_hunt_verify.py` · **Log:** `window_hunt_verify.log`
(every symbolic check returns exact zero). Reruns: `window_hunt.py` and
`mt_window_constants.py` re-executed from scratch; outputs **bit-identical** to the
committed logs (modulo runtime line). No `latex/` edit, no commit.

---

## Verdict table

| # | claim | verdict |
|---|---|---|
| 1 | The functional `m_λ(ψ)` optimized is the one the certificate consumes | **CONFIRMED** |
| 2 | Diagonalization: `⟨Kc_n,c_m⟩ = −δ_{nm}/(nπ)²`, linear term `4Σ_{n even} a_n/(nπ)²` | **CONFIRMED** (by hand and by exact symbolic integration, all parities) |
| 3 | Convexity, coercivity, and the affine-slice minimiser argument | **CONFIRMED** (one gap the exploration itself already fills: coercivity, not bare convexity, gives existence) |
| 4 | Constraint inactivity at `ψ*`, and the scope of the [CCLM17]-removal claim | **CONFIRMED**; suggested Appendix-D wording **CORRECTED** (two phrases) |
| 5 | Cotangent identity `4/3 − Σ 8/((2kπ)²((2kπ)²−2)) = ½ + 2^{−1/2}cot(2^{−1/2})` | **CONFIRMED** (proved by hand; 60-dps check) |
| 6 | Finite-L: gain `~0.08/L²`, rate constant `0.704570` not profile-improvable | **CONFIRMED** (rerun + envelope argument supplied) |
| 7 | Controls and Hessian reproduce independently | **CONFIRMED** (bit-identical rerun; Hessian theory re-derived) |

**APPENDIX-D UPGRADE: safe-with-changes** (the two wording changes under claim 4).

---

## 1. Is the functional the certificate's? — CONFIRMED

Derived independently from the article's own text, not from the exploration:

* `latex/family-theorem.tex` **D.5** (ll. 4089–4098) carries verbatim
  `m_λ(v) = [∫v² + λ²∬|s−s'|v(s)v(s')ds ds'] / (λ(∫v)²)`, all integrals over
  `[−½,½]`, with `v = φ²` rescaled (`φ²(u) = v(u/L)`), `m_λ(1) = 1/λ + λ/3`,
  and `m_1 = R` of AF26 Lemma 5.6. This is exactly `window_hunt.py`'s object:
  same sign on the kernel term, same `λ`-placement (`(1/λ)·∫v²/(∫v)² + λ·moment`),
  same domain.
* The certificate consumption: `gevrey-window-functional.md` §1 chain (1.2) gives
  `N₀ˢ ≥ (2 − R − o(1))N` and distinct `≥ ½(3 − R)N`; both strictly decreasing in
  `m`, so one minimisation problem. Matches `window-hunt.md` §1.
* **Boundary terms:** the collapsing identity was re-derived by hand.
  With `Ψ(u) = ∫_{−½}^u ψ`: integrating by parts,
  `∫_{−½}^u (u−v)ψ(v)dv = ∫_{−½}^u Ψ`, then
  `∬|u−v|ψψ = 2∫ψ(u)W(u)du` with `W' = Ψ`, `= 2[ΨW]−2∫Ψ² = 2S∫Ψ − 2∫Ψ²`.
  No boundary term is dropped; E1 is the general identity. For even `ψ`,
  `Ψ(u)+Ψ(−u) = S` gives `∫Ψ = S/2`, hence the repo's even-only form
  `S² − 2∫Ψ²` — the exploration's scope note on `R_generic` is accurate.
* **Plateau vs full window / the ramp:** D.5's own statement is that the limit
  constant is a plateau statement with the ramp costing
  `+0.704570/L + O(L⁻²)` (verified below); the exploration's split — minimise the
  limit functional outright, then treat finite `L` separately in its §6 — matches
  the article's structure. The `λ`-vs-`λ₁` reading of `lem:diag` (ll. 1612–1626)
  does not touch profile optimality: convexity below holds for every
  `λ < π/√2 = 2.2214`, covering both.

No wrong object. The most-likely failure mode did not occur.

## 2. The diagonalization — CONFIRMED (by hand, then symbolically)

Basis `c_n(u) = cos(nπ(u+½))`, complete orthogonal on `[−½,½]`, `‖c_n‖² = ½`,
`∫c_n = 0` for `n ≥ 1` (they span the mean-zero subspace).

**By hand.** `F(u) := (Kc_n)(u)` satisfies `F'' = 2c_n`, so
`F = −2c_n/(nπ)² + α + βu`. Endpoint values (elementary integrals, `t = v+½`):
`F(−½) = ∫₀¹ t·cos(nπt)dt = ((−1)ⁿ−1)/(nπ)²` and `F(½) = −F(−½)`. Solving,

```
β = [F(½) − F(−½)] + 2((−1)ⁿ−1)/(nπ)² = −2F(−½) + 2F(−½) = 0   for every n,
α = ((−1)ⁿ+1)/(nπ)²  =  2/(nπ)² (n even),  0 (n odd).
```

The dangerous case — an odd affine part `βu`, which `∫c_m = 0` would **not**
annihilate against odd `c_m` — vanishes identically. Hence, exactly,

```
K c_n = −2c_n/(nπ)² + α_n·1     ⇒   ⟨Kc_n, c_m⟩ = −δ_{nm}/(nπ)²   (all n, m ≥ 1),
⟨K1, c_n⟩ = ⟨Kc_n, 1⟩ = α_n = 2/(nπ)² (n even), 0 (n odd),   ⟨K1,1⟩ = 1/3.
```

The kernel is diagonal on **all** of `L²` — even–even, odd–odd, and every cross
block — not merely on the even sector. With `a₀ = ∫ψ = 1`,
`ψ = 1 + Σa_n c_n`:

```
m₁(ψ) = 1 + ½Σa_n²  +  1/3 + 4Σ_{n even} a_n/(nπ)² − Σ a_n²/(nπ)²
      = 4/3 + Σ_{n≥1} a_n²(½ − 1/(nπ)²) + 4Σ_{n even} a_n/(nπ)² ,
```

sign and parity of the linear term exactly as claimed (only even modes; sign `+`,
whence the negative even coefficients of the minimiser).

**Symbolically.** `window_hunt_verify.py` §A computes every `⟨Kc_n,c_m⟩`, `1 ≤ n,m ≤ 5`
(all four parity blocks) and `⟨K1,c_n⟩`, `n ≤ 6`, by sympy exact integration with
the kernel split at `v = u`: every entry equals the claim **exactly** (symbolic
zero difference). §B computes `m₁(cos√2 u)` fully symbolically — no quadrature,
no identity — and gets `m₁ − (½ + 2^{−1/2}cot 2^{−1/2}) = 0` exactly, likewise
`m_{0.9}(cos(0.9√2 u)) = (cot θ + θ)/√2` exactly at `λ = 9/10`.

## 3. Convexity / domain / the affine slice — CONFIRMED, with one sharpening

* Quadratic coefficients `½ − 1/(nπ)² ∈ [½ − 1/π², ½) = [0.3987, 0.5)`: positive
  **and bounded away from zero**. Relative to `‖·‖₂²` (`‖c_n‖² = ½`) the
  restricted spectrum is `1 − 2/(nπ)² ∈ [0.7974, 1)`, as claimed.
* The slice `∫ψ = 1` is the right one: `m_λ` is homogeneous of degree 0, and on
  `{∫ψ = 0}` the numerator is positive definite (spectrum above), so `m → +∞`
  approaching that set; minimising over `{∫ψ ≠ 0}` mod scaling ≡ minimising on
  the slice. The certificate's own normalisation (`a`, `b` of D.7) cancels or is
  consumed elsewhere; nothing pins a different slice.
* **The one logical gap in the write-up's phrasing, already filled by its own
  content:** "strictly convex ⇒ unique global minimiser" is false in infinite
  dimensions for bare strict convexity (no minimiser need exist). What holds here
  is stronger: the spectrum is bounded below by `1 − 2/π² > 0`, so the quadratic
  is **coercive** on the slice, and the exploration in fact exhibits the
  minimiser explicitly (`a*_n = −4/((nπ)²−2)` even, `0` odd — an `ℓ²` sequence,
  each term minimised independently since the form is separable, with summable
  minima). Existence + uniqueness therefore hold; the write-up's own coercivity
  certificate (its §4.3(ii)) is exactly the missing hypothesis, so this is a
  presentational point, not an error. If the argument is ported to Appendix D,
  say "diagonal with eigenvalues bounded below by a positive constant" rather
  than only "strictly convex".
* General `λ`: coefficient of `a_n²` is `(½ − λ²/(nπ)²)/λ`, positive iff
  `λ < nπ/√2`; worst case `n = 1` gives `λ < π/√2 = 2.2214`. Confirmed;
  covers `(0,1]` and Part II's `(1,2)`.
* Per-mode minimisation checked symbolically (§E of `window_hunt_verify.py`):
  `a* = −4/((nπ)²−2)`, per-mode minimum `−8/((nπ)²((nπ)²−2))`, exactly.

## 4. Constraint inactivity and scope — CONFIRMED; wording CORRECTED

The article's actual list (v1 §7.1 quoted in `lem:diag`'s proof; D.1 items
(i)–(v); AF26 Lemma 5.6's `ψ > 0`): at `ψ*_λ = cos(√2λs)`, `λ ≤ 1`:

* even, analytic (H1) — strict;
* `min ψ* = cos(λ/√2) ≥ cos(1/√2) = 0.7602 > 0` (H7) — strict;
* strictly decreasing in `|s|` since the argument stays in `[0, 1/√2] ⊂ [0, π/2)`
  (H4) — strict;
* `0 ≤ ψ* ≤ 1` (H2) holds in the max-1 scaling; the bound `ψ*(0) = 1` is touched
  at one point, but H2 never binds the *optimisation* because `m_λ` is
  0-homogeneous — the exploration says exactly this;
* H5/H6 (`‖φ''‖₁ ≪ 1`, the ramp) are the finite-`L` infrastructure, priced in
  D.1(v)/D.3 and in §6 of the hunt — not profile freedom. Correct.

Since §4's minimisation used none of these and the minimiser satisfies all of
them strictly (or vacuously), "every constraint inactive" is right.

**Scope of the [CCLM17] removal.** Correctly limited: the claim is that *our*
functional's profile optimality now has a self-contained proof, removing the
Remark's dependence on AF26 Lemma 5.6 → [CCLM17] and hence the inherited
kernel-class caveat *from the profile question only*. The `≤ 0.6819`
certificate-class ceiling (AF26 §7.2) is explicitly left untouched. Honest.

**Two corrections to the suggested Appendix-D wording** (`window-hunt.md` §7):

1. "`m_λ` is diagonal in the cosine basis with strictly positive coefficients"
   — `m_λ` also has a linear term; say "*the quadratic part of* `m_λ` on
   `{∫ψ = 1}` is diagonal … with coefficients `(½ − λ²/(nπ)²)/λ` bounded below
   by a positive constant, hence `ψ*_λ` is the unique global minimiser".
2. "independently of [CCLM17], whose kernel class is a different and larger
   optimisation" — "larger" mixes categories. [CCLM17]'s optimisation is over
   pair-correlation kernels/majorants, not window profiles; the abstract's
   caveat (ll. 142–149) is that AF26's kernel class is a *restriction* of the
   Montgomery–Taylor class. Say "independently of [CCLM17], which optimises a
   different object (pair-correlation kernels, not window profiles)".

## 5. The cotangent identity — CONFIRMED (proved)

Claim: `4/3 − Σ_{k≥1} 8/((2kπ)²((2kπ)²−2)) = ½ + 2^{−1/2}cot(2^{−1/2})`.

Proof (by hand). Partial fractions:
`8/((2kπ)²((2kπ)²−2)) = 4[1/((2kπ)²−2) − 1/(2kπ)²]`.
First piece: with `z = 1/(π√2)` (so `(2kπ)² − 2 = 4π²(k² − z²)`, `πz = 1/√2`),
the cotangent expansion `Σ_{k≥1} 1/(k²−z²) = (1 − πz·cot πz)/(2z²)` gives
`4Σ 1/((2kπ)²−2) = 1 − 2^{−1/2}cot(2^{−1/2})`.
Second piece: `4Σ 1/(2kπ)² = ζ(2)/π² = 1/6`.
Hence the sum is `(1 − 2^{−1/2}cot 2^{−1/2}) − 1/6` — exactly the intermediate
the exploration states — and
`4/3 − sum = 4/3 − 1 + 1/6 + 2^{−1/2}cot(2^{−1/2}) = ½ + 2^{−1/2}cot(2^{−1/2})`. ∎

Numerically re-checked at **60 dps** (`window_hunt_verify.py` §C): agreement to
`< 10⁻⁵⁵`. The 30-digit ceilings printed in `window-hunt.md` §8
(`0.672500703679411645734379790803` / `0.836250351839705822867189895402`) and
the permanent gap `0.0058340370127449790677` all reproduce digit-for-digit.

## 6. Finite-L claims — CONFIRMED

* `mt_window_constants.py` re-run from scratch: output **bit-identical** to the
  committed log, including `kappa_MT-rate = 0.7045697` at `λ = 1` (Richardson)
  and `0.8479354` at `λ = 0.9`, and the 18-digit ceilings.
* `~0.08/L²`: from the hunt's own §6 table, `gain·L²` = 0.263, 0.175, 0.114,
  0.098, 0.085 at `L` = 12.3, 20, 50, 100, 1000 — converging to ≈ 0.08 from
  above; "~0.08/L²" is an asymptotic statement and is supported.
* "`0.704570` not profile-improvable" gets a structural justification the hunt
  leaves implicit, supplied here: at fixed `w = 1/L` the map
  `P ↦ m₁(P·ϱ_B²)` is again a strictly convex quadratic (same kernel), and the
  MT plateau is the exact minimiser of the `w = 0` problem, so its gradient at
  finite `w` is `O(1/L)`; by the two-sided coercivity bound the re-optimisation
  gain is `O(gradient²) = O(1/L²)`. The optimised and MT rate columns must —
  and do — share the leading `1/L` constant. Claim upgraded from empirical to
  structurally forced.
* The hunt's own caution that the finite-`L` gain is not free (Cauchy scale
  `A_K = 2πK/(r₀L)` vs D.3's `A/9 ≪ 1`) is consistent with D.2–D.3 as written.

## 7. Numerics as evidence — CONFIRMED

* `window_hunt.py` re-executed: **bit-identical** to `window_hunt.log`
  (diff empty after stripping the runtime line). All asserts passed; controls
  reproduce `1.3274992963205883` at 16 digits by E1/E2, `2.7e−11` by E3 with the
  predicted `O(N⁻³)` ratio 8.
* Hessian: the prediction `(1 − 2/((2k)π)²)/(∫ψ_MT)²` was re-derived here:
  `cos(2πku) = (−1)^k c_{2k}` (mean-zero, so `∫ψ` is unchanged), and on the
  slice the exact quadratic gives Hessian `(1 − 2/(nπ)²)` per unit `‖·‖₂²`,
  transported by `a_{2k} = ±c_k/S₀`, `S₀ = √2 sin(1/√2)`. The script's observed
  match (`1.4e−8`, finite-difference floor) is a genuine sixth confirmation.
* The two ansatz-free solves are what they claim: the Nyström route
  `min m₁ = 1/∫g` for `(I+K)g = 1` is correct (`ψ = g/∫g` on the slice gives
  `m₁ = const = 1/∫g`), and the FEM functional
  `J(Ψ) = ∫Ψ'² + 2∫Ψ − 2∫Ψ²`, `Ψ(∓½) = 0/1`, is exactly `m₁` under the
  hand-verified identity of §1 above, convex by Poincaré (`π² > 2`).

---

## Final assessment

The claimed proof is correct. The diagonalization is exact (verified
symbolically, all parity blocks), the linear-term structure is exact, the
convexity constant `1 − 2/π²` is right, the minimiser is `cos(√2λs)` uniquely
over `L²` on the slice for every `λ < π/√2`, the cotangent identity is a
theorem, and the constants `0.672500703679…`/`0.836250351839…` are hard ceilings
for this certificate's profile freedom. The only repairs are (i) the two wording
corrections to the proposed Remark text (claim 4) and (ii) stating coercivity —
eigenvalues bounded below — rather than bare strict convexity if the argument
enters Appendix D (claim 3).

**APPENDIX-D UPGRADE: safe-with-changes** — (a) phrase the Remark as: the
quadratic part of `m_λ` on `{∫ψ = 1}` is diagonal in `cos(nπ(s+½))` with
coefficients `(½ − λ²/(nπ)²)/λ ≥ (½ − λ²/π²)/λ > 0`, hence coercive and strictly
convex, hence `ψ*_λ = cos(√2λs)` is the unique global minimiser; (b) replace
"whose kernel class is a different and larger optimisation" by "which optimises
a different object (pair-correlation kernels, not window profiles)"; (c) keep
the [CCLM17]-removal claim scoped to the profile question, as `window-hunt.md`
§7 already does.
