# FF-WALL — does the linear-D₀ wall exist over F_q[t], where RH is a theorem?

**Date: 24 Aug 2026.  Status: CANDIDATE — all mathematics below is
candidate until hostile Fable verification; all computations are in-repo
reproducible (scripts in this directory).**

Brief: RH-LANDSCAPE.md entry 2. Wall under test: the two-sided linear-D₀
theorem of VERDICT-V2.md (including the 23 Aug addendum with the written-out
lower-bound derivation and its three premises). Architecture context: MAP.md
(both revisions), TAIL-REWRITE.md §§1–3 (envelope hypotheses (E1)–(E4),
suppression condition (S) against the strip charge e^{L/2}).

**Verdict in one line: the wall STANDS over F_q[t], and it hardens — from
"margin D₀ ≳ L/100" to "no localized certificate exists at all" — in the
world where RH is Weil's theorem. The wall is therefore a property of the
proof architecture, not evidence about zeros; and the mechanism by which
truth escapes it in F_q[t] is precisely the abandonment of premises (2) and
(1), i.e. the Zone D door, not a better window.**

---

## 1. The question

Over F_q[t], RH for Dirichlet L-functions of polynomial modulus is Weil's
theorem: for primitive χ mod P(t), deg P = d, the L-function is a polynomial
of degree d−1 in u whose inverse roots all have modulus √q. The dichotomy
(RH-LANDSCAPE entry 2): if the analogue of our two-sided linear-D₀ wall
stands where RH is true, the wall says nothing about zeros and sharpens what
Zone D must abandon; if it falls, the felling mechanism is an import
candidate.

## 2. The dictionary (set up precisely and honestly)

Fix q prime, P(t) monic irreducible of degree d (irreducibility ⇒ every
nontrivial character mod P is primitive; the unit group is cyclic of order
M = q^d − 1). For nontrivial χ:

    L(u, χ) = Σ_{f monic} χ(f) u^{deg f} = Σ_{n=0}^{d−1} A_n(χ) u^n,

a polynomial because A_n = 0 for n ≥ d (complete character sums: each
residue class mod P is hit equally often). Write
L(u, χ) = Π_{j=1}^{d−1} (1 − α_j u).

**Weil (RH):** |α_j| = √q for all j — except that an *even* χ (trivial on
F_q^*; for q = 2 every character) carries one trivial inverse root α = 1,
the remaining d−2 on |α| = √q. The trivial root is the function-field
shadow of the archimedean Γ/pole bookkeeping — it exists, and it is *one
explicit point*, not a continuous archimedean factor.

**Explicit formula (exact, finite).** With Λ the polynomial von Mangoldt
function and c_n(χ) := Σ_{deg f = n} Λ(f)χ(f), taking u·d/du·log of the
Euler product versus the factorization gives, for every n ≥ 1,

    c_n(χ) = − Σ_{j=1}^{d−1} α_j^n .

Derivation: log L = Σ_π Σ_k χ(π)^k u^{k·deg π}/k ⇒ u L′/L = Σ_n c_n u^n;
and u L′/L = −Σ_n (Σ_j α_j^n) u^n from the product. Verified numerically to
1e−14 (§4a), both against literal prime-power enumeration and against
Newton's identities on the A_n.

**The window.** The number-field window φ (compact support [−L/2, L/2] on
the log-prime axis) becomes a *finite vector* w = (w_1, …, w_N) of weights
on degrees 1..N. The transform is the polynomial

    W(z) = Σ_{n=1}^N w_n z^n ,

and the pairing with zeros is exact: writing α_j = q^{σ_j} e^{iθ_j}
(σ_j = 1/2 by Weil, but the architecture does not know that),

    Σ_n w_n q^{−n/2} c_n(χ) = − Σ_j W(α_j/√q) = − Σ_j W(q^{σ_j−1/2} e^{iθ_j}).

On-circle zeros are evaluated at z = e^{iθ_j}: the unit circle is the
critical line. **Bandwidth:** L := N·log q (so X^{1/2} = e^{L/2} = q^{N/2},
matching the article's normalization).

**The strip and its charge (derived).** Elementary bounds localize the
inverse roots without RH: the Euler product converges for |u| < 1/q, so
no zeros there, i.e. |α_j| ≤ q; the functional equation (u ↔ 1/(qu)) gives
|α_j| ≥ 1. Hence σ_j ∈ [0, 1] and y := σ_j − 1/2 ∈ [−1/2, 1/2] — the exact
analogue of the critical strip. A blind evaluation costs

    |W(q^y e^{iθ})| ≤ q^{N|y|} · (angular envelope) ,

so the strip charge is q^{N|y|} = e^{L|y|}, blind maximum e^{L/2} —
**premise (2) transfers verbatim.** (For the article's TV-class windows the
(E1)-type factorization holds with computable C_E by Abel summation on the
tilted coefficients w_n q^{ny}; the tail computation in §4c uses the raw
sup over y, which any envelope only exceeds — favorable to the
architecture.)

**The margin D₀** is angular distance from the certified arc I. Structural
difference number one: the zero space is the *compact* circle — total room
2π — where the number-field ordinate axis is ℝ.

**The Paley–Wiener class.** Compact support ⇒ entire of exponential type
becomes finite support ⇒ polynomial of degree N. The analogue is EXACT:
premise (3) transfers, and more rigidly (a polynomial of degree N has at
most 2N zeros on the circle; no Cartwright/Krein delicacies exist —
everything in the Poisson–Nevanlinna representation becomes finite and
computable).

## 3. The crux: the finite log-integral theorem [PROVED — candidate]

The brief asked whether the Poisson/log-integral budget — the engine of the
wall's lower half — has a finite analogue, a weaker one, or none. Answer:
**it has an exact finite analogue (Jensen's formula / subharmonicity of
log|W| on the disk), and the analogue is STRONGER, because harmonic measure
on the compact circle does not decay.** In the number field the budget
weight is the half-plane Poisson kernel at i, 1/(π(1+t²)): far tail regions
are asymptotically free to suppress, and that decay is exactly what makes
D₀ ≍ L *affordable*. On the circle every arc costs full price.

### 3.1 FF budget theorem

**Window class (the article's class, transcribed):** 0 ≤ w_n ≤ 1; a single
plateau at height 1 whose top reaches degree ≥ N − w′; monotone ramps
(hence total variation TV(w) ≤ 2, counting the implicit zeros beyond the
support edges).

**Theorem FF-B (candidate).** For every window in the class and every N,

    ∫_{−π}^{π} ( −log|W(e^{iθ})| )⁺ dθ  ≤  B(w′)
       :=  (p₊/p₋)·2π(1+log 2)  +  (2π/p₋)·w′·log 2
        =  9·10.6407… + 6π·log 2·w′  =  95.75 + 13.07·w′ ,

independent of N. Consequently, suppression |W| ≤ e^{−S} on a tail set of
angular measure m forces **m·S ≤ B(w′)**.

*Derivation (each constant computed; verification: ff_budget.py prints
them).*

1. **(TV/Abel bound — the analogue of |φ̂(t)| ≤ 2/|t|.)** With
   S_k(z) = Σ_{n≤k} z^n, |S_k(e^{iθ})| = |sin(kθ/2)/sin(θ/2)| ≤ π/|θ| on
   [−π, π]. Abel summation W = Σ_k (w_k − w_{k+1}) S_k gives
   |W(e^{iθ})| ≤ TV·π/|θ| ≤ 2π/|θ|. Hence
   ∫_{−π}^{π} log⁺|W| dθ ≤ ∫ log(2π/|θ|) dθ = 2π(1 + log 2) = 10.6407… .
2. **(Plateau bigness — the analogue of φ̂(i) ≥ e^{L/2−2w}.)** The plateau
   contains degree N − w′, so W(2) ≥ 2^{N−w′}.
3. **(Reversal.)** V(z) := z^N W(1/z) is a polynomial (w_0 = 0), with
   |V(e^{iθ})| = |W(e^{iθ})| and V(1/2) = 2^{−N} W(2) ≥ 2^{−w′}, i.e.
   log|V(1/2)| ≥ −w′ log 2.
4. **(Finite Poisson–Nevanlinna.)** log|V| is subharmonic, so
   log|V(1/2)| ≤ (1/2π)∫ P_{1/2}(θ) log|V(e^{iθ})| dθ, with the disk
   Poisson kernel at radius 1/2 pinched between p₋ = (1−½)/(1+½) = 1/3 and
   p₊ = (1+½)/(1−½) = 3. (In the number-field argument this step is the
   Krein/Cartwright + Blaschke discussion; here it is three lines, and the
   zeros of V — the Blaschke defects — only help, exactly as there.)
5. Rearranging with steps 1–3:
   ∫(−log|W|)⁺ dθ ≤ (1/p₋)[p₊·2π(1+log 2) + 2π·w′ log 2] = B(w′). ∎

### 3.2 The wall analogue, and the answer "linear / better / absent"

The tail lemma's suppression condition (S) demands the envelope beat the
blind strip charge: |W| ≤ e^{−L/4} on the whole off-window region (the
envelope is nonincreasing, TAIL-REWRITE (E2); e^{−L/4} is the conservative
level — the honest FF count-versus-main bookkeeping demands slightly more,
which only sharpens what follows). If the certified arc I has length T_arc
and the buffer has width D₀ per side, the suppressed set has measure
m = 2π − T_arc − 2D₀, and Theorem FF-B forces

    m · L/4  ≤  B(w′)      ⇒      T_arc + 2D₀  ≥  2π − 4B(w′)/L .

So the honest answer to the brief's three-way question is: **the budget
constraint applies in a form strictly harsher than linear.** "D₀ ≍ N" is
not the wall here; the wall is

    D₀ ≥ π − O(w′/L)   (for a pointlike certified arc) —

the window-plus-buffer must swallow the whole circle except an arc of
angular measure ≤ 4B(w′)/L → 0. Equivalently: at bandwidth L, blind-strip
suppression is affordable on at most 4B/L radians ≈ 2B/(π log q)
resolution cells (a constant number as N → ∞, ≈ 100 cells at q = 2,
w′ = 2 — a vanishing *fraction* of the N cells). A certificate localized
to any fixed sub-arc of the circle is impossible at large L; and the
"certificate" that covers everything certifies only the total zero count,
which is trivially deg L = d − 1. **The architecture, with its three
premises intact, can prove nothing nontrivial in the world where RH is
true.**

Two robustness remarks (both LP-verified in §4b):

- *Leaving the window class does not help.* For any polynomial normalized
  only by a non-exponentially-small extreme coefficient (|w_N| = 1, say),
  Jensen's formula proper gives mean_θ log|W| ≥ log|w_N| = 0 while
  sup log|W| ≤ log N, whence m·S ≤ (2π − m)·log N: logarithmic in N, still
  hopeless against L/4. The number-field K-box trick — concentrating the
  Poisson budget — has no purchase here: concentration exploits the
  *decaying* half-plane weight, and the circle has none.
- *The probe version collapses too.* Even the weaker demand "suppress only
  on the probe arc [D₀, 2D₀]" (the VERDICT-V2 probe) has cost
  min(D₀, π−D₀)·L/4 ≤ B: the probe arc itself must shrink like 1/L.

### 3.3 Where the number-field wall's leniency comes from

Same three premises, same budget engine, one archimedean difference: the
number-field budget is spent against the weight 1/(π(1+t²)) on a
*non-compact* axis, so the full-tail demand costs only (L/4)·O(1/D₀) and
linear D₀ pays it. Over F_q[t] the dual of the degree axis is the compact
circle, harmonic measure is bounded below (p₋ > 0), and the same demand
costs (L/4)·m outright. **The linear-D₀ affordability — the fact that the
NF architecture survives at all — is the archimedean artifact. The wall
itself is not.**

## 4. Computations

Reproduce: `python3 ff_lfunc.py && python3 ff_budget.py && python3
ff_tail.py` (total ≈ 1 min; numpy 2.0.2, scipy 1.13.1). Logs:
ff_lfunc.log, ff_budget.log, ff_tail.log; JSON: results_*.json.

### 4a. Implementation sanity (Weil verified before anything downstream)

Exact L-polynomials by character-sum enumeration over all monic f, dlog
tables over the full cyclic group; five cases, 393 characters (one case
exhaustive: all 254 nontrivial characters mod an irreducible octic over
F_2):

| q | d | characters | max Weil deviation | trivial root (even χ) | explicit formula rel. dev. |
|---|---|---|---|---|---|
| 2 | 8  | 254 (all; all even) | 5.1e−15 | 3.7e−15 | 8.7e−15 |
| 2 | 12 | 39  | 2.5e−14 | 7.0e−15 | 9.1e−15 |
| 3 | 8  | 40 (22 even/18 odd) | 5.8e−15 | 8.6e−15 | 6.2e−15 |
| 3 | 10 | 30  | 1.2e−14 | 2.7e−14 | 7.4e−15 |
| 5 | 6  | 30  | 8.0e−15 | 1.3e−14 | 7.2e−15 |

Every root modulus is q^{−1/2} to machine precision; even characters carry
exactly one trivial root at 1; c_n(χ) from literal prime-power enumeration
equals −Σ_j α_j^n and equals the Newton recursion on the A_n. PASS.

### 4b. The budget experiment (LP; the crux measured)

For window classes on degrees 1..N, minimize the maximum of |W(e^{iθ})|
over the tail |θ| ∈ [D₀, π] (LP over 24 modulus directions, 600-point
grid; reported S* = −log max|W| re-evaluated on a 6000-point grid).
Class A = the article class (plateau + monotone ramps, w′ = 2):

| N | D₀ = π/4 | D₀ = π/2 | D₀ = 3π/4 | demand L/4 (q=2 / 3 / 5) |
|---|---|---|---|---|
| 32  | S* = −0.27 | 0.879 | 2.660 | 5.5 / 8.8 / 12.9 |
| 64  | −0.45 | 0.880 | 2.566 | 11.1 / 17.6 / 25.7 |
| 128 | −0.53 | 0.878 | 2.528 | 22.2 / 35.2 / 51.5 |
| 256 | −0.58 | 0.865 | 2.511 | 44.4 / 70.3 / 103.0 |

Findings, all as Theorem FF-B predicts:

- **Saturation.** S* is N-independent to three digits while the demand
  grows linearly in N. At D₀ = π/4 (tail measure 3π/2) not even |W| ≤ 1 is
  achievable on the tail (S* < 0).
- **Budget law.** S*·m ≈ 2.8 (D₀ = π/2) and ≈ 3.9–4.2 (D₀ = 3π/4) — well
  under the cap B(2) = 121.9 (the analytic constant is generous by ~30–40×;
  the *law* m·S ≤ const(w′), N-free, is what the wall needs, and it holds
  with room). Ramp sweep at N = 128: S*·m = 0.10, 2.76, 8.55, 19.9 for
  w′ = 1, 2, 4, 8 — the budget is governed by the ramp width, exactly as
  the number-field budget π(2w+1)+3 is.
- **Class robustness.** Relaxed class (0 ≤ w ≤ 1 free, one pinned cell):
  S* saturates at 4.70. Free coefficients in [−1,1] with w_N = 1: S* ≈
  0.95, below the (2π−m)/m·log N cap and not growing. No shape in or near
  the class approaches the demand.
- **Feasibility frontier: empty.** Largest N with S* ≥ N log q/4 at
  D₀ = π/2, scanned over N = 8..384: **none**, for q = 2, 3 and 5. The
  blind-strip tail demand is unmeetable at every tested bandwidth, not
  merely asymptotically.

### 4c. The certificate tail against real zeros (the price of premise (2))

q = 3, d = 10, eight odd primitive characters (all 9 zeros of each on the
circle, §4a), trapezoid window N = 24 (L = 26.4), arc centered at τ = 0.
true = Σ_{|θ_j| ≥ D₀} |W(e^{iθ_j})|²; blind = same zeros charged
sup_{|y|≤1/2} |W(q^y e^{iθ_j})|² (raw sup — any (E1) envelope is larger);
both / main = |W(1)|². Worst case over characters, w′ = 2:

| D₀ (cells of 2π/N) | true/main | blind/main | blind/true per configuration |
|---|---|---|---|
| 1 | 6.8e−02 | 2.1e+09 | 7.6e+11 |
| 2 | 1.1e−02 | 9.8e+08 | 7.6e+11 |
| 4 | 1.2e−03 | 3.4e+08 | 1.3e+12 |
| 8 | 3.5e−04 | 5.0e+07 | 7.0e+11 |
| 10 | 2.8e−04 | 2.9e+07 | 3.5e+12 |

(w′ = 8 variant in ff_tail.log: same shape, true/main reaching 2.6e−05.)
The Weil-informed tail is negligible (≤1% of main) from **two resolution
cells** of margin. The blind tail *never* drops below 10⁷ × main at any
margin up to D₀ = 10 cells ≈ 0.83π: no D₀ < π rescues the blind
certificate, exactly as §3.2 says. The measured price of premise (2) is
the factor blind/true ≈ 10^{11..12} ≈ q^N = 2.8e+11 — the strip charge in
the flesh, at a bandwidth as small as N = 24.

### 4d. The architecture works once premise (2) is dropped

Same machinery, zeros now known on the circle (Weil imported): the
explicit formula turns degree-≤N prime sums into power sums
P_n = −q^{−n/2}c_n(χ), and a Fejér-smoothed arc indicator counts zeros in
arbitrary arcs. q = 3, d = 8, six odd characters × four arcs:

| bandwidth N | max |count* − exact| |
|---|---|
| 8 (= d) | 0.795 |
| 16 | 0.540 |
| 32 | 0.508 |
| 64 | 0.490 |

Bandwidth N ≈ d already localizes integer zero counts to error < 1 (the
residual ≈ 0.5 is Fejér edge smoothing; Beurling–Selberg majorants would
tighten it — not needed for the verdict). Localization is *easy* here —
the circle is small and the zeros are few — once the strip charge is
capped. The impossibility of §3.2/§4b is entirely premise (2)'s doing,
with premise (1) (pointwise, adversarial positions) as accomplice.

## 5. The verdict

**The wall stands, in a world where RH is true — so the wall is a
statement about the certificate architecture, not about zeros.** Stronger:
over F_q[t] the three-premise architecture does not merely pay a linear-D₀
tax, it is *vacuous* — the only affordable certificate is the global one,
whose content (the total number of zeros) is the degree of a polynomial.
Weil's theorem lives next door to this wall and is untouched by it,
because Weil's proof (positivity/cohomology — spectral input) never enters
the architecture: it *is* the maximal premise-(2) destroyer.

**Premise autopsy — which premises are archimedean?** None of the three.

1. *Pointwise suppression at adversarial zero positions* — transfers
   verbatim (the blind pairing admits any (σ, θ) in the strip-annulus).
2. *The blind strip charge e^{L/2}* — transfers verbatim and is derived,
   q^{N|σ−1/2|} on σ ∈ [0,1], from the Euler product and the functional
   equation alone.
3. *The Paley–Wiener class* — transfers exactly, and more rigidly:
   finite support ⇔ polynomial, and the log-integral budget's finite
   analogue (Jensen/subharmonicity) is *cleaner* than the Cartwright-class
   original.

What IS archimedean is the number-field wall's *leniency*: the decaying
harmonic weight 1/(1+t²) of the non-compact dual axis, which lets linear
D₀ pay the full-tail bill. F_q[t] removes that luxury and the same three
premises then forbid certificates altogether. The NF linear-D₀ optimum
(K-box, VERDICT-V2) is real but is best understood as the non-compactness
dividend — the most the architecture can ever extract from window shape.

**How the truth escapes in F_q[t] — the mechanisms, named.** Exactly the
two escapes VERDICT-V2's structural statement predicts, and no third:

- *Premise (2) removal:* Weil's theorem caps the strip factor at 1 — the
  strongest possible "zero-free region input." §4d shows the architecture
  then functioning perfectly at bandwidth N ≈ d. History even walked this
  road incrementally: partial Hasse–Davenport-era bounds |α| ≤ q^{3/4}
  narrow the strip (charge e^{L/4}) before Weil closed it — strip
  narrowing *is* the road, and it was traveled by spectral/cohomological
  input, never by window improvement.
- *Premise (1) removal:* the Katz–Sarnak equidistribution results — the
  showcase theorems of the FF world — are family averages over Frobenius
  conjugacy classes: configuration averaging in our vocabulary.

**Import candidate?** No new mechanism to import — and that is the
informative outcome. What F_q[t] exports is a *negative* certainty plus a
confirmation: (i) premise-(3) shopping (window classes, K-box-style
budget concentration) has an absolute ceiling — the budget theorem is
robust to the entire class and to leaving it (§4b, classes B/C), so the
Zone D campaign should spend no further nights on windows; (ii) the only
door is the one Zone D already faces: cap the strip factor (zero-density
deletion — the weak, importable form of what Weil does maximally) and/or
average over configurations (the Hua–Yang §3 mechanism). The FF world is
the limit case in which that door is opened fully and the wall becomes
irrelevant rather than breached.

**What does NOT transfer (honesty box).**

- *The collapse itself.* The FF wall is harsher because the zero space is
  compact; nothing here worsens the number-field wall beyond VERDICT-V2's
  two-sided D₀ ≍ L, which stands on its own derivation. F_q[t] brackets
  it: same premises, same engine, harsher geometry.
- *Constants and thresholds.* No archimedean place, no small primes — the
  A5/A7-type threshold pain has no analogue; no FF constant informs an NF
  constant.
- *The full escape.* F_q[t] imports RH itself; the number field can import
  only zero-density surrogates. The *direction* transfers, the strength
  does not.
- *Finite zero count.* d−1 zeros versus log-density shells: FF shell
  bookkeeping trivializes, so nothing here stresses (E2)–(E4)'s shell
  machinery.

## 6. Confidence ledger

**PROVED (candidate — pending hostile verification):** the dictionary of
§2 (polynomial L, explicit formula, strip localization σ ∈ [0,1], strip
charge e^{L|y|}); Theorem FF-B with B(w′) = 95.75 + 13.07w′ and its
corollary m·L/4 ≤ B (§3.1–3.2); the class-B/C caps (log N law). All
elementary; the referee should attack step 4 (subharmonic Poisson bound)
and the TV/Abel constant first.

**COMPUTED (exact arithmetic + LP, logs in-repo):** Weil verification and
explicit-formula verification at 1e−14 over 393 characters (§4a); the
suppression saturation, budget law, ramp-width linearity, class
robustness, and empty feasibility frontier (§4b); the blind/true ≈ q^N
tail gap and the two-cell Weil-informed margin (§4c); arc-count
localization at N ≈ d (§4d).

**CONJECTURED (from data, not load-bearing):** the true extremal budget
constant is far below B(w′) — measured S*·m at D₀ = π/2 runs 0.10, 2.76,
8.55, 19.9 for w′ = 1, 2, 4, 8, i.e. ≈ 30–40× under the cap, near-linear
in w′ for w′ ≥ 2; the saturation values' mild D₀-dependence suggests the
sharp FF budget lives on the harmonic measure of the tail arc — a pretty
follow-up, unnecessary for the verdict.

---

*Files: ff_lfunc.py (exact L-functions, Weil + explicit-formula suite),
ff_budget.py (LP suppression/budget experiment), ff_tail.py (blind vs
true tail; Weil-informed counting); logs ff_*.log, data results_*.json.
Nothing outside experiment-function-field/ was touched.*
