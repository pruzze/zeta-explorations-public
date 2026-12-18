# Referee-grade notes on Hua–Yang, arXiv:2608.16034v2 — 25 Aug 2026

**Paper.** Zhixu Hua and Xiufan Yang, *Simple and distinct zeros in a
prime-modulus Dirichlet family from near-microscopic to polylogarithmic
heights*, arXiv:2608.16034v2 [math.NT], 24 Aug 2026, 35 pp.
File `external-review/hua-yang-2608.16034v2.pdf`,
md5 `629f734753bfcdf840ddab3625e31dcd`.

**Purpose and stance.** A full referee-grade pass, written to be *sent to
the authors* as a useful list — the kind of report a generous expert
referee would produce before journal submission. Our previous deep read
(`hua-yang-v2-assessment.md`, 25 Aug) already concluded the v2 extension
is sound; this pass re-verifies at referee depth, closes the one item
that read left open (the Selberg recall, now checked at source), and adds
two things the authors can use: a concrete improvement of their height
floor within their own method, and an explanation of why the floor sits
where it does. Findings are labelled CORRECT / MINOR / SUBSTANTIVE, with
confidence labels. Every constant below was recomputed
(`scratchpad/verify_hy.py`, 25 Aug); nothing is recalled from memory.

**Headline.** No substantive issue found anywhere in the paper. All
numerical constants verify, all bookkeeping closes, all imported
hypotheses are satisfied inside their stated ranges uniformly in T, and
the one external input our previous read could not check — the Selberg
family-averaged argument estimate as recalled by Hiary–Zhao — is now
verified against Hiary–Zhao's paper and matches verbatim, range included.
The list in Part D is short because the paper is clean.

---

## Part A — Verification sweep

### A.1 Numerical constants (all recomputed)

| constant | paper | recomputed | verdict |
|---|---|---|---|
| C_MT = 3/2 − (1/√2)cot(1/√2) (p. 1, (2.4)) | 0.672500703679… | 0.6725007036794116 | CORRECT |
| C_d = (1+C_MT)/2 (p. 1, (2.4a)) | 0.836250351839… | 0.8362503518397058 | CORRECT |
| c\*\_λ (11.3), p. 30 | √2 tan(λ/√2)/(1+(λ/√2)tan(λ/√2)) | direct quadrature of λa²/(b+λ²J) at v = cos(√2λs) for λ = 0.3, 0.7, 1.0 agrees to 9–10 digits (0.291274916, 0.602426468, 0.753296068) | CORRECT |
| 2 − 1/c\*\_1 = C_MT and (3 − 1/c\*\_1)/2 = C_d (p. 31) | — | both verified algebraically (1/c\*\_1 = (1/√2)cot(1/√2) + 1/2) and numerically to 16 digits | CORRECT |
| Lemma 3.4 shell data (pp. 8–10): 2κ = 1/6, 1/4 − ε = 1/20, 5/(8κ) = 15/2, 1.73/κ = 20.76, q^{δ₀/24} = Q, q^{−δ₀/8} = Q^{−3}, q^{1−δⱼ/6}·q^{δⱼ/24} = q^{1−δⱼ/8}, Σe^{−j/8} = 8.51 | — | all verified | CORRECT |
| Interlock exponent β = (1+η)/(1+η/2) = 2(1+η)/(2+η) > 1 iff η > 0 (§12, p. 32) | — | verified at η = 0.1, 0.5, 1, 2 | CORRECT |

### A.2 Lemma-by-lemma bookkeeping (re-derived in this pass)

- **(3.2)–(3.4), family count (pp. 7–8): CORRECT.** The exact
  argument-principle identity (3.2) is consistent with Hiary–Zhao's
  (1) after Stirling — HY keep the gamma integral exact rather than
  O(1), which is exactly what survives at T → 0. Conductor term
  (q−2)T·log(q/π)/π; log-π and (q−2)-vs-q corrections are O(qT) ⊂
  O(qT log(T+2)) and O(TQ) = O(q); relative errors log(T+2)/Q + 1/H
  vanish uniformly at both endpoints of (2.1). Lemma 3.2's shift υ_q
  and Lemma 3.1's conjugation symmetry close the endpoint conventions
  with no half-weights; zeros at ordinate exactly 2T in, exactly T out,
  matching the half-open convention.
- **Lemma 3.4 deletion (pp. 8–10): CORRECT**, line by line, including
  every hypothesis of HZ Theorem 2 at the point of use: δⱼ ≥ 24 log Q/Q
  > 15/(2Q); Q ≤ H_j ≤ q^{1/48} < q^{1/20}; 2H_j ≥ 2Q > 20.76/Q; the
  prefactor 4.79/12 + 4.12/(4H_jQ − 20.76) uniformly bounded. Sum
  qQ·Q^{−3}·8.51 ≪ q/Q². The reduction to δ ≥ δ₀ witnesses via the
  functional equation introduces no factor 2, as claimed.
- **Lemma 3.6 (pp. 10–11): CORRECT** given BMOR Theorem 1.1
  (published, Math. Comp. 90 (2021); their constants 0.22737/1.567 not
  re-derived here, but HY's use is O-level — any explicit constants
  would do). Both branches, U = 4 base case, and the two-unit-window
  cover of the shell verified; primitivity holds since q is prime.
- **Prop 4.1 + Lemma 4.2 (pp. 12–14): CORRECT.** The contour argument,
  the H₁/H₂ polarization for complex tests, the support computation
  (4.12), Hermiticity, and the exactly-diagonal orthogonality (4.17)
  (valid because X = q^λ < q) all check. The convention audit
  zρ = γ − iδ (4.6) is stated where it matters.
- **§5 Gabor layer (pp. 14–18): CORRECT.** Poisson–Gabor (5.6): only
  the zero dual mode survives because supp(Ĥ) ⋐ (−L, L) and dual
  frequencies are multiples of L; Σ|p_k(t)|² = LΦ(0) = aL² checks
  (Φ = (φ²)^, ∫φ² = aL). (5.3)'s two identities verified by change of
  variables. Prop 5.2's error O(qQ/L) = O(q); Lemma 5.3's three
  exponents 2A−2, A−3/2, 2A−3 all exceed 1 exactly when A > 5/2 (the
  cross term binds); Prop 5.4's kernel comparison (5.21)–(5.23) via
  Cauchy–Schwarz verified.
- **§§6–7 moments (pp. 19–22): CORRECT.** First moment: family
  orthogonality kills the prime side up to the principal correction,
  |P₀\*| ≪ √X by Lemma 7.1, relative cost q^{λ/2−1}Q^{−1}. Second
  moment: (7.5) verified ((φ²∗φ²)(x) = L(v∗v)(x/L)); the Stieltjes
  computation (7.7) verified including ∫₀¹ s(v∗v) ds = J(v)/2; the
  assembled main term q∆LQ²{b+λ²J}/2π normalizes to (1−2θ)N_q/c_λ(v)
  exactly. The reciprocal classes: nm ≡ ±1 (mod q) forces nm ≥ q+1, the
  phase bound (7.9) gives 2/log(nm) ≪ Q^{−1}, and the
  partial-permutation Cauchy–Schwarz (7.10) gives ≪ L² — total
  O_λ(qL²), raw O(qQ²), relative O(1/H), *uniformly at every height*
  (as our v1 read noted, this bound never used the window's location).
- **§8 certificate (pp. 22–25): CORRECT.** Lemma 8.2 re-verified: the
  inline Ky Fan prefix inequality, the Abel summation, and both
  eigenvalue-pairing cases ((p−1)² + x² + (4−2p)x ≥ 0 with minimum at
  x = max(0, p−2); (s−2)² + 1 > 0). The three counting identities under
  (8.5) hold using only m_j ≥ 2 and n_ℓ ≥ 1; Prop 8.3's three
  implications verified directly. The orbit structure (ρ, 1−ρ̄ distinct
  iff off-line, same ordinate, positive index ≤ 1 via Sylvester on the
  range of B) checks.
- **§9 tail (pp. 26–28): CORRECT.** Lemma 9.1: ‖φ^{(m)}‖₁ =
  L^{1−m}‖ψ^{(m)}‖₁, the m-optimization at m ≈ (L|r−τ|)^{1/s}, and the
  lattice-sum absorption via subadditivity of x^{1/s} all re-derived.
  Prop 9.2: (9.2.2) dist ≥ θT checked for both sides of I; near-line
  charge e^{L|δ|} ≤ Q^{24λ}; far-line goodness charge |γ|^{24λ} with
  |γ| > Q; the local count (9.2.3) ≪ (T+1)Q from Lemma 3.6; the remote
  region starts its suppression at exp(−c(λQ·n)^{1/s}), which
  dominates every polynomial in Q and in the shell index (this also
  silently absorbs a (T+1)^{24λ} ≤ Q^{24λA₀} factor in (9.2.8) — see
  Part D item 2). The Siegel-zero sentence is airtight: a real zero
  with |δ| ≥ δ₀ has |γ| = 0 ≤ q^{|δ|/24}, so χ is bad; otherwise it is
  near-line local. The β > 1 interlock is the load-bearing line and is
  correct: H^{1/s} ≥ (log Q)^{2(1+η)/(2+η)}, exponent > 1 iff η > 0.
- **§10 assembly (pp. 28–29): CORRECT.** Bad characters are handled
  by the universal eigenvalue cap Σ(4x−x²) ≤ 4d alone — no per-character
  matrix bound is ever needed; deletion cost d|B_q|/N_q ≪ Q^{−2},
  T-independent. The trace-norm transfer triple (Q^{−B}/H, Q^{−B}/√H,
  Q^{−2B}/H) verified, including the family Cauchy–Schwarz
  Σ‖Ĝχ‖_F ≪ q√(TQ). Enlarging good-subfamily counts to N_q on both
  sides is in the correct (safe) direction in all three inequalities.
- **§11 variational layer (pp. 29–31): CORRECT.** Euler equation,
  extremizer, and (11.3) verified numerically (A.1). The
  conditional-negative-definiteness identity ∫∫|s−t|f f = −2∫F² and the
  Wirtinger constant π² give strict convexity for 0 < λ ≤ 1 since
  2λ²/π² < 1; uniqueness follows. The Gevrey approximation
  ψ_n = (v\*_λ)^{1/2}ζ_n is sound: v\*_λ > 0 on the closed interval
  (√2λ/2 ≤ 0.708 < π/2), so the square root is analytic in a fixed
  neighbourhood, and a(v_n), b(v_n), J(v_n) converge (the J-continuity
  bound |J(f)−J(g)| ≤ ‖f−g‖₁(‖f‖₁+‖g‖₁) is right).
- **§12 uniformity table (p. 32): CORRECT.** Every entry re-derived
  against the proofs; each is a function of Q and H only, vanishing
  uniformly under H ≥ (log Q)^{1+η}, T ≤ Q^{A₀}. The order-of-limits
  discipline (q → ∞ first; then θ ↓ 0, window, sup over λ < 1) is
  respected at every step; no auxiliary parameter is ever q-dependent.

### A.3 The flagged external input: Selberg's averaged argument estimate

**Verified at source — CORRECT.** We fetched Hiary–Zhao
(arXiv:2512.14907v2, the paper's [10]) and checked their §1: they
recall, attributing to [Sel46, Theorem 8], that for every
0 < ε ≤ 1/4 and |t| ≤ q^{1/4−ε},
E[S(t,χ)] := (q−2)^{−1} Σ_{χ≠χ₀} S(t,χ) = O(1) *unconditionally*, with
the implied constant depending only on ε — word for word the form and
range of HY's (3.3), including the same q−2 nonprincipal characters mod
a prime q. HZ's Theorem 2 also matches HY's Theorem 3.3 verbatim (same
constants 4.79, 4.12, 1.73; same hypotheses σ ≥ 1/2 + 5/(8κ log q),
|t₁|,|t₂| ≤ q^{1/4−ε}, t₂−t₁ ≥ 1.73/(κ log q); same ineffective q₀(κ),
which HZ state openly). Selberg 1946 itself was not re-derived (the
Norwegian original is not at hand), but the recall chain is solid: HZ
work through Selberg's proofs in detail (they even correct a misprint
in one of Selberg's lemma statements), and their own explicit machinery
(their Lemma 7) natively operates on |t| ≤ 2q^{1/4−ε}, corroborating
the range. Robustness note: HY apply (3.3) only at
|t| ≤ 2T + υ_q ≤ 2.25(log q)^{A₀} — *polylogarithmic* in q — so the
theorem survives even a drastic weakening of the range (any
|t| ≤ q^{c}, c > 0, or far less, suffices). Confidence: HIGH.

### A.4 Edge cases and degenerate parameters — all CORRECT

- **T at the floor** ((log Q)^{1+η}/Q, physical height → 0): Lemma 3.2
  works (υ_q < T/4 > 0); the gamma-integral difference is O(qT); the
  O(q) endpoint errors are relative 1/H ≤ (log Q)^{−1−η}; the
  local/remote split of Prop 9.2 degenerates gracefully (local far-line
  set is empty since goodness forces |γ| > Q > 4T+1).
- **T at the ceiling** (Q^{A₀}): shifted endpoints ≤ 2.25Q^{A₀} ≤
  q^{1/20} for large q; all polynomial-in-T factors are beaten by
  exp(−c(log Q)^β), β > 1.
- **η near 0**: β ↓ 1; uniformity in η is *not* claimed and §12 says
  so explicitly. Honest.
- **A₀ large**: enters only polynomially; absorbed the same way.
- **Small q**: everything is asymptotic and the deletion inherits HZ's
  ineffective q₀(κ) — acknowledged implicitly by quoting HZ's
  "q ≥ q₀(κ)" (see Part D item 3).
- **Multiplicity and orbit conventions**: Remark 2.2's contribution
  table is consistent with (8.5) in all cases, including multiple
  critical-line zeros and off-line orbits.
- **Uniformity claim**: the o_{η,A₀}(1) is a maximum of finitely many
  explicit error scales, each bounded by an explicit function of Q and
  H alone (§12 table) — the uniformity over the whole range from
  o(1)-height to (log q)^{A₀} is genuine, not asserted.

**Part A verdict: no substantive issue; no gap; three cosmetic items
(Part D). Confidence: HIGH on internal mathematics; HIGH on the
Selberg/HZ import (source-checked); MEDIUM-HIGH on BMOR's published
constants (not re-derived; used only qualitatively).**

---

## Part B — The gift: a lower floor from a Beurling–Ingham window class

**Claim (verified hostilely in this pass; survives).** The floor
(log log q)^{1+η}/log q in Theorem 2.1 is not optimal for the paper's
own architecture. Replacing the Gevrey class by a slightly larger
Carleman class lowers it to

    T ≥ (log log q)(log log log q)^{2+η} / log q,
    equivalently  H = TQ ≥ (log Q)(log log Q)^{2+η},

with the same constants C_MT, C_d, the same fixed-parameter discipline,
and the Gevrey order/floor lock (s = 1 + η/2) dissolved — η survives
only as the (log log Q)^η margin. Every other error scale in the §12
table already needs only H → ∞, so the floor is set solely by the tail
interlock, and this is exactly the term the window class improves.

**The precise surgery.** Define the window class by

    ‖ψ^{(m)}‖_∞ ≤ C_ψ R_ψ^m · m! (log(m+2))^{2m}     (m ≥ 0)

in place of (2.5.1)'s C_ψR_ψ^m(m!)^s. Four facts, all elementary:

1. *The class admits the needed cutoffs, explicitly.* Let μ be the
   infinite convolution of centred boxes of half-widths
   a_k = c₀δ/(k log²(k+2)), so Σ_k a_k = δ and
   c₀ = 1/Σ_k 1/(k log²(k+2)) = 0.5297… (an Ingham-type construction).
   Set ζ = 1_{[−p,p]} ∗ μ with p = 1/2 − 3δ. Then ζ ∈ C_c^∞,
   0 ≤ ζ ≤ 1, supp ζ ⊆ [−1/2+2δ, 1/2−2δ], ζ ≡ 1 on
   [−1/2+4δ, 1/2−4δ], and since each box convolution obeys
   ‖(β_k∗f)′‖_∞ ≤ ‖f‖_∞/a_k,

       ‖ζ^{(m)}‖_∞ ≤ ∏_{k≤m} a_k^{−1}
                   ≤ (c₀δ)^{−m} m! (log(m+2))^{2m}.

   (The Denjoy–Carleman sum Σ M_m/M_{m+1} ≍ Σ 1/(m log²m) converges,
   so non-quasianalyticity is no accident; the construction just makes
   it explicit.)
2. *The class is an algebra containing analytic functions*, so §11 is
   untouched: with ψ_n = (v\*_λ)^{1/2}ζ_n, Cauchy bounds
   ‖f^{(j)}‖_∞ ≤ C j! r^{−j} for the analytic factor and Leibniz give
   ‖(fζ)^{(m)}‖_∞ ≤ C′(2max(r^{−1},R))^m m!(log(m+2))^{2m}. The
   convergence a(v_n), b(v_n), J(v_n) → optimum is verbatim, so the
   constant C_MT is unchanged.
3. *Lemma 9.1's proof goes through verbatim* with one change: the
   optimization over m. From |φ̂(w)| ≤ Le^{L|δ|/2}·C R^m
   m!(log(m+2))^{2m}/(L|w|)^m, take m = ⌊c₁ D/log²(2+D)⌋ with
   D = L|r−τ| and c₁ = 1/(3eR): then log(m+2) ≤ log(2+D) makes the
   bracket ≤ 1/(3e) < e^{−1}, and

       ‖u(r−iδ)‖² ≤ C L² e^{L|δ|} exp[−c·D₀/log²(2+D₀)],
       D₀ = L·dist(r, J).

   The lattice sum absorbs as before: t ↦ t/log²(2+t) is increasing
   (sup_u 2u/((2+u)log(2+u)) = 0.7467 < 1, computed) and
   ϕ(D+u) ≥ max ≥ (ϕ(D)+ϕ(u))/2, so the shell factor splits off a
   convergent series exactly as in the Gevrey case.
4. *Prop 9.2's four-way split is unchanged*; only the interlock line
   moves. The binding requirement (their (9.2.4)) becomes

       c·λθH/log²(2+λθH) ≥ (24λ + 1 + A₀ + B) log Q,

   which holds uniformly once H ≥ (log Q)(log log Q)^{2+η}, since then
   the left side is ≳ (log Q)(log log Q)^η. The remote region starts
   at exp(−c·λQn/log²(Qn)), which still annihilates every polynomial
   in Q and in the shell index, and the far-line charges are absorbed
   as before.

**What changes in the paper:** §2.2 (the class definition and the line
s = 1 + η/2), Lemma 9.1 (the display and the choice of m), one line of
Prop 9.2 (the interlock), §11's cutoff construction (Θ_s replaced by
the box-convolution ζ above — arguably simpler than the Faà di Bruno
estimate), and the §12 table's two tail rows. Nothing in §§3–8, §10
refers to the Gevrey order; the moment layer needs only ψ ∈ C_c^∞ fixed
with the polynomial envelope (5.8). We enumerated the consumers of the
Gevrey hypothesis and this list is complete.

**Sharpness of the gift.** The exponent 2 can be lowered: any Beurling
weight with convergent log-integral works (e.g. (log(m+2))^{(1+ε)m}
gives floor (log Q)(log log Q)^{1+ε+η}, and iterated logs push
further), so the true limit of this method class is
H ≍ log Q up to iterated-log factors — but it is never reached (Part
C). We propose the log² version because its constants are computed and
machine-checked in our repository: the construction and envelope above
are the ones in our `experiment-height-axis/TAIL-REWRITE.md` (§4, with
c₀ = 0.5297 and the monotonicity constant 0.7467 verified by script),
and the analogous bookkeeping for a companion finite-box window is
kernel-checked in Lean (`lean/ZetaGap/ZetaGap/HeightAxis.lean`: exact
tail integrals, doubling, suppression identities). One remark for
completeness: a q-dependent K-box window (K ≍ log Q boxes) would reach
H ≍ log Q up to constants, but breaks the paper's fixed-parameter
discipline and would force a re-audit of every o(1); we do not
recommend it.

**Confidence: HIGH** on the class swap and the resulting floor
(elementary, self-contained, every constant computed); MEDIUM-HIGH on
"no other consumer of the Gevrey hypothesis" (checked by enumeration
against the full text).

---

## Part C — The explanation: why the floor sits where it does

This is offered as information about the method class, not as a claim
on the theorem. It is our own analysis (an instantiation of the
two-sided barrier we audited for our polylog-height manuscript,
`experiment-height-axis/VERDICT-V2.md`), re-derived independently for
this note in the paper's normalization.

**The obstruction.** Let ψ ≠ 0 be as in the paper: real, even,
nonnegative, supported in [−1/2, 1/2]. Then ψ̂ is entire of exponential
type ≤ 1/2 and bounded on ℝ (Cartwright class), and the
Poisson–Nevanlinna representation in the upper half-plane at z = i
(Boas, *Entire Functions* §6.5; Koosis, *The Logarithmic Integral* I)
gives a fixed, window-only budget for its log-integral: since
ψ̂(i) = ∫ψ cosh ≥ ∫ψ > 0, mean type ≤ 1/2, and Blaschke ≤ 0,

    B_ψ := (1/π) ∫ (−log|ψ̂(t)|)⁺/(1+t²) dt
         ≤ 1/2 + log⁺(‖ψ‖₁) − log(∫ψ)  =  1/2   for ψ ≥ 0 with ∫ψ ≥ 1,

and in general B_ψ ≤ 1/2 + log⁺(1/∫ψ) — a constant fixed with the
window. If |ψ̂| ≤ e^{−S} on ±[ξ₀, 2ξ₀] with ξ₀ ≥ 1, the two-sided cost
(ψ̂ is even) is at least 2S·(1/2)(1/ξ₀ − 1/(2ξ₀)) = S/(2ξ₀), whence

    ξ₀ ≥ S/(2π B_ψ).

**Instantiation at the paper's parameters.** The proof's own tail
requirement (the interlock behind (9.2.4)) demands suppression
S ≥ (24λ + 1 + A₀ + B) log Q of ψ̂ at scaled distance ξ₀ = λθH. The
exponent 24 is not decorative: with any zero-density input of the
current shape (family count ≪ q^{1−cδ}·…, as in HZ Theorem 2), a
deletion that removes only o(q) characters must set its goodness
threshold at δ₀ ≳ log Q/Q, so surviving characters can still carry
zeros with e^{L|δ|} as large as a fixed positive power of Q adjacent to
the window — the demand S ≳ c log Q is forced by the deletion budget,
not chosen. Combining:

    H ≥ S/(2π λθ B_ψ) ≥ c(λ, θ, A₀, ψ) · log Q.

**Consequences.** (i) Within the method class — fixed compactly
supported window, per-zero pointwise trace-norm removal, deletion fed
by a q^{−cδ}-shape density theorem — *no window can push the floor
below H ≍ log Q*, i.e. below T ≍ log log q / log q physical. The
paper's floor (log Q)^{1+η} and Part B's (log Q)(log log Q)^{2+η} both
respect this, and Part B's sits within an iterated-log factor of the
wall: the remaining gap between (log Q)(log log Q)^{1+} and log Q is
exactly the Denjoy–Carleman residue — compact support forces the decay
exponent ω to have convergent log-integral ∫ω(t)/t² dt (else ψ would be
analytic on a strip, hence zero), so ω(t) = ct is unreachable while
every ω(t) = ct/(log t·… iterated) is admissible. In this precise sense
the paper's mechanism is now essentially optimal in the window
variable, and Part B extracts what remains. (ii) The two named escapes
from the wall are: a zero-density estimate with savings at scale
δ ≍ 1/Q (a "log-free at bandwidth scale" input, which would cap the
strip charge at O(1) and collapse the demand S), or abandoning per-zero
pointwise removal for a family-averaged treatment of the exterior
zeros. Both are genuinely open. (iii) The endpoint H ≍ 1 (their §12) is
a further, different obstruction — counting and certificate, exactly as
their §12 says — and is untouched by any window choice.

**Confidence:** HIGH on the budget inequality and its arithmetic
(elementary given Poisson–Nevanlinna, all steps displayed above);
MEDIUM on the framing claim that δ₀ ≳ log Q/Q is forced for *every*
deletion scheme built on current density technology (we verified it for
HZ-shaped inputs; a cleverer grading could shift constants but not the
log Q shape). The method-class caveat is essential: this is an
obstruction for this proof architecture, not for the theorem.

---

## Part D — The list (paste-ready for a letter)

### (i) To fix or clarify — all minor; nothing affects correctness

1. **Notation collisions** (throughout): B denotes the parity function
   B(t) in (4.18)/(7.11), the partial-sum function B(y) in (7.6), and
   the arbitrary tail power B in Prop 9.2 / §10 / §12; likewise b is
   both ∫v² (2.9) and the positive-index bound in Lemma 8.2. Renaming
   the tail exponent (e.g. B → B₀ or β₀) would cost three lines and
   spare the reader.
2. **(9.2.8), p. 27:** the far-line remote charge is written
   (n+1)^{24λ}, but the zero has |γ| ≤ 4T+1+n, so a factor
   (T+1)^{24λ} is silently absorbed into "either dominates every fixed
   polynomial in Q". True, but half a sentence saying so would save a
   careful reader ten minutes.
3. **Effectivity, p. 8:** Theorem 3.3 inherits Hiary–Zhao's
   uncomputed q₀(κ), so Theorem 2.1's threshold in q is ineffective. A
   one-line remark would make this transparent; Hiary–Zhao state it
   openly and it costs nothing.
4. **Cosmetic, p. 19:** with (6.4)'s sign convention P₀\* equals
   P_{χ₀,L} itself and Σ_{χ≠χ₀} P_{χ,L} = −P₀\*; the sentence
   "removing the principal term leaves the correction polynomial"
   could display this identity. Also, Lemma 9.1's "constants depending
   on the lattice spacing" (p. 26) means the *scaled* spacing 2π, not
   the q-dependent 2π/L.

### (ii) Checked and correct — for the record

5. We verified, by independent recomputation: the constants C_MT, C_d
   and the variational formula (11.3) (numerically to 9+ digits at
   three values of λ, and the identity 2 − 1/c\*₁ = C_MT); the full
   shell bookkeeping of Lemma 3.4 with every hypothesis of Hiary–Zhao's
   Theorem 2 at the point of use; the uniform counting formula (3.4) at
   both endpoints of the height range; the first- and second-moment
   arithmetic of §§5–7 including (7.5), (7.7), the reciprocal-class
   bound (7.9)–(7.10), and the normalization to (1−2θ)N_q/c_λ(v); the
   rank–trace Lemma 8.2 (including the inline Ky Fan inequality and
   both pairing cases) and the certificate arithmetic of Prop 8.3; the
   Gevrey sampling Lemma 9.1 and all four pieces of Prop 9.2, including
   the Siegel-zero coverage and the β > 1 interlock; the assembly §10
   including the universal-cap treatment of bad characters and the
   trace-norm transfer; the convexity proof of §11; and every entry of
   the §12 error table. **We found no error and no gap.**
6. **The Selberg import is verified at source.** We checked
   Hiary–Zhao's paper directly: their recall of [Sel46, Theorem 8] is
   exactly your (3.3) — same averaged form, same range |t| ≤ q^{1/4−ε},
   unconditional, constant depending only on ε — and their Theorem 2 is
   your Theorem 3.3 verbatim. Since you apply (3.3) only at
   |t| ≤ 2.25(log q)^{A₀}, your use sits exponentially deep inside the
   stated range.

### (iii) The improvement

7. **Your floor can be lowered to T ≥ (log log q)(log log log q)^{2+η}/log q
   with no change to the constants**, by replacing the Gevrey class
   G^s_c by the Carleman class ‖ψ^{(m)}‖_∞ ≤ CR^m m!(log(m+2))^{2m}
   (a Beurling–Ingham class; non-quasianalytic since Σ1/(m log²m) < ∞).
   Explicit cutoffs are the box convolutions ζ = 1_{[−p,p]} ∗
   (∗_k boxes of half-width c₀δ/(k log²(k+2))), c₀ = 0.5297…, with
   ‖ζ^{(m)}‖_∞ ≤ ∏_{k≤m}a_k^{−1}; the class is an algebra containing
   analytic functions, so §11's approximation ψ_n = (v\*_λ)^{1/2}ζ_n
   works verbatim and C_MT is untouched. In Lemma 9.1, optimizing
   m ≈ cD/log²(2+D) yields decay exp(−cD/log²(2+D)) in place of
   exp(−cD^{1/s}); Prop 9.2's interlock then reads
   cλθH/log²(λθH) ≥ (24λ+1+A₀+B)log Q, satisfied uniformly once
   H ≥ (log Q)(log log Q)^{2+η}. Only §2.2, Lemma 9.1, one line of
   Prop 9.2, §11's cutoff, and two rows of the §12 table change; the
   s–η lock disappears. Part B above has the full detail; the envelope
   constants are computed (and the companion bookkeeping
   machine-verified) in our repository.

### (iv) The explanation

8. **Your floor's location is forced, and item 7 is essentially the
   end of the window road.** For any fixed compactly supported window,
   ψ̂ is Cartwright of type 1/2 with log-integral budget
   B_ψ ≤ 1/2 + log⁺(1/∫ψ) (Poisson–Nevanlinna at z = i), so suppression
   to e^{−S} at scaled distance ξ₀ costs ξ₀ ≥ S/(2πB_ψ). Your
   architecture needs S ≳ (24λ+1+A₀+B)log Q — and this is not a choice:
   any deletion built on a q^{−cδ}-shape density theorem that removes
   only o(q) characters must leave strip charges polynomial in Q. Hence
   H ≳ c·log Q for this whole method class: no window reaches below
   T ≍ log log q/log q physical. Your (log Q)^{1+η} and item 7's
   (log Q)(log log Q)^{2+η} both respect the bound, the residual gap
   being exactly the Denjoy–Carleman admissibility residue (compact
   support forces a convergent log-integral of the decay exponent). The
   two named ways past it are a density estimate with savings at scale
   δ ≍ 1/Q, or a family-averaged (non-pointwise) treatment of exterior
   zeros; the H ≍ 1 endpoint is a further obstruction of a different
   kind, as your §12 already says. We offer this as context, with the
   derivation included so it can be checked, not as a constraint on
   what you try next.

---

*Protocol note: assessment of an external paper; Parts B and C contain
derivation-level mathematics of ours re-verified in this session
(constants in `scratchpad/verify_hy.py`; window constants previously
verified in-repo, TAIL-REWRITE.md and v2_pending_check.py; K-box
companion kernel-checked in HeightAxis.lean). Sources fetched this
session: arXiv:2512.14907v2 (Hiary–Zhao), full text.*
