# Height-axis inventory — every T-dependence in the proof (Phase 0)

**Night of 22–23 Aug 2026.** Sources: `latex/family-theorem.tex` (v2.4 line
numbers), the C4(i) audit paragraph (tex:549–612), the tail lemma
(tex:1180–1330), cor:tail (tex:1330–1390), Lemma 4.4 + case (iv)
(tex:1729–1955), admissibility table A1–A8 (tex:361–465).
Status: **inventory verified against the article's own audit; the two
"candidate" rows below are tonight's derivations, unverified.**

## The budget

Every lower-bound demand on T is a term measured against the certificate
budget `Tl`, `l = log(qT/2π) = (1+o(1)) log q` throughout the polylog range.

## Complete list of T-consumers

| # | site | term | demand on T | binding? |
|---|------|------|-------------|----------|
| F1 | Lemma 4.4 off-diagonal, standalone term (tex:1748) | `2π(log qX)³/(Tl) ≈ 16π(log q)²/T` | `T ≫ (log q)²` | **YES (floor)** |
| F2 | A6 + buffer: `D₀ ≤ T`, loss `N(I'\I) ≍ D₀l`, `D₀ = (3λ/8)²(1+ε₀/4)²l²` (tex:390, 520, 1330) | `4D₀/T ≍ 4l²/T` | `T ≫ (log q)²` | **YES (floor)** |
| F3 | trace error, Lemma trace Step 2 (tex:399, 581) | `4l/T` | `T ≫ log q` | no (dominated) |
| F4 | B.6 end-effect ratio (tex:583) | `≍ (log T)(log L)/T` | `T ≫ (loglog q)²` | no |
| F5 | G3 side condition | `T² ≫ ℓ_{1,χ}` | `T ≫ (log q)^{1/2}` | no |
| F6 | A8 same-sign `4q^{-1/2}`-term (tex:399) | — | none | no |
| C1 | A5: `X < q/2` ⟺ `log T < l/loglog q + log π` (tex:587) | ceiling | `log T = o(log q/(loglog q)²)` — **far beyond polylog** | soft ceiling |
| C2 | trace Step 4: `√X/q ≤ q^{-1/2}T^{1/2}` | ceiling | `T = q^{o(1)}` | soft ceiling |

**Conclusion of Phase 0.** The ceiling `(log q)^A` is pure convention — the
proof tolerates `log T = o(log q/(loglog q)²)`. The floor is set by exactly
two independent terms, F1 and F2, both at `(log q)²`. Third place (F3) is a
full factor `log q` lower. Repairing either of F1/F2 alone moves nothing;
repairing both moves the floor to the next constraint standing.

## Candidate repairs (Phase 1 derivations — UNVERIFIED, hostile review pending)

### R-B1: F1 is an over-statement of its own proof (no new mathematics)

In the endgame `X < q/2` cases (i)–(iii) are empty (tex:1946: `m ≡ ±n (mod q)`
with `m+n, |m−n| < q` forces `m = n`, which is the diagonal lemma). Case (iv)'s
proof produces, at the endgame:
- `2√X/q`-part → `X(log X)³/q = o(1)` (`X/q ≤ e^{-log q/loglog q}·T^λ → 0`
  beats every log power);
- `r(m)^{-1/2}`-part via Cauchy–Schwarz →
  `(log X)²((X/q+1)(2+log q))^{1/2} = (1+o(1))(log q)^{5/2}` ;
- same-sign diagonal → `≪ (log q)² q^{-1/2}`.

So in the endgame regime the display's standalone `(log qX)³ ≈ 8(log q)³` can
be replaced by `≪ (log q)^{5/2}`, and F1's demand relaxes to
**`T ≫ (log q)^{3/2}`** (rate `(log q)^{-ε}` at `T = (log q)^{3/2+ε}`).
The `(log q)³` standalone term of the near/far opposite-sign engine
(tex:1855) belongs to classes empty in the endgame.

Possible further gain (NOT claimed): the CS step ignores equidistribution of
`m̄ (mod q)`; Weil/Kloosterman bounds on `#{m ≤ X : m̄ ∈ ±[R,2R]}` might push
`(log q)^{5/2}` toward `(log q)²`. Open; genuinely new analysis.

### R-B2: the Gevrey-2 ramp is not optimal for band-limited decay (Ingham swap)

F2's `l²` is the strip-vs-decay fight (cor:tail): off-line zeros cost
`X^{1/2} = e^{λl/2}` (Step 2 strip factor), crushed by the Gevrey-2 envelope
`e^{-(4/3)√D₀}` only when `√D₀ ≳ l` ⟹ `D₀ ≍ l²`.

But Gevrey-2 (`e^{-c√r}`) is far from the band-limited optimum. Classical
Ingham construction: replace the ramp mollifier by
`μ = ∗_k (2a_k)^{-1} 1_{[-a_k,a_k]}`, `a_k = c₀w/(k log²(k+2))`,
`Σ a_k = w`; then `φ = 1_{[-P,P]} ∗ μ` is a flat-top of the same support and
plateau, and `φ̂(ξ) = (2 sin Pξ/ξ)·∏_k sinc(a_k ξ)` obeys
`|φ̂(x−iy)| ≤ e^{(P+w)|y|}·(2/|x|)·exp(−c·w|x|/log²(w|x|))`.
The envelope beats the strip factor at `D₀/log²D₀ ≳ Cl`, i.e.
**`D₀ ≍ l (log l)² = (log q)(loglog q)²`**, so F2's demand relaxes to
`T ≫ (log q)(loglog q)²`. Bonus: the Ingham prefactor is `O(1)` against
`C_ϱ = 2.6·10⁴`, which should collapse A7's `q₀` thresholds.

Consumption sites to re-verify under the swap: lem:gevrey (replaced),
lem:tail Steps 2–4 (envelope integrals — the `∫√u e^{-2c√(wu)}` evaluations
become `∫ e^{-cu/log²u}`), cor:tail (new D₀), A6/A7 recomputed, B.5/B.6 end
effects (envelope at distance ≍ T — Ingham is *stronger* there:
`e^{-r/log²r} < e^{-c√r}` once `r > log⁴r`), Lemma F (believed
envelope-generic — verify), trace lower bound Riemann-sum step
(decay-generic — verify). The window shape constraints kept by construction:
same support, same plateau, `0 ≤ φ ≤ 1`, even, `a`- and `b`-constants of A3
unchanged in form.

### The wall (structural, this method): `T ≫ (log q)·(log log q)`

Beurling–Levinson log-integral theorem: `φ̂ ≢ 0` band-limited forces
`∫ log(1/|φ̂(r)|)/(1+r²) dr < ∞`; decay `e^{-cr/log r}` is inadmissible
(the integral diverges), `e^{-cr/(log r)^{1+δ}}` is admissible. Hence ANY
envelope-decay treatment of off-line zeros with a length-`X = e^L` window
needs `w(D₀) ≥ L/2` with `∫w(r)/r² < ∞` ⟹ `D₀ ≳ L log D₀`, and A6/buffer
force `T ≫ D₀`. **No choice of window in this architecture reaches
`T ≍ log q`.** Below the wall, off-line zeros must be handled by deletion
(zero-density shells, as Hua–Yang §3 do at `|t| ≤ 1`) instead of decay —
that is the genuine joint frontier with their machinery.

## The resulting map (if R-B1 and R-B2 both survive verification)

```
T:  1 ──────── log q ── L·(loglog)² ─── (log q)^{3/2} ───── (log q)^{2+ε} ──── q^{o(1)}
    │ HY-side:  │  WALL │               │                    │                  │
    │ needs     │ (Beur-│  F2' zone     │   F1' floor        │  current v2.4    │ soft
    │ deletion, │ ling) │  (Ingham ok,  │   (CS-limited;     │  theorem         │ ceiling
    │ their §3  │       │   F1 blocks)  │   Weil might eat)  │                  │ (A5)
```
