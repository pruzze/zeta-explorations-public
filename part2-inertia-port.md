# Part II, the zero side: an unconditional inertia port of the
# Özlük–CLLR argument (modular form)

**Version 0.2, 2026-08-13.** Companion to
`family-theorem-draft.md` (Part I) and the working notes
`gevrey-family.md` §4c–§4g. Goal: state and prove-in-skeleton the
*modularized* theorem — everything except the prime-side asymptotics,
which enter as a single named hypothesis. Nothing here assumes GRH.

## 1. Setup

Family: the CLLR arrangement — moduli q with smooth weight W(q/Q),
W supported in (1,2), and primitive characters χ mod q. (For q prime
this is the q−2 non-principal characters of Part I; the W-average over
moduli is what buys support beyond 1 on the prime side.)

Window: I = (T, 2T], T = (log Q)^{2+ε₀}, margins D₀ as in §5 below.
Bandwidth: fix λ ∈ (1, 2); L := λ·log(qT/2π) ≤ (2−δ)·log Q·(1+o(1))
for q ≍ Q, X := e^L = (qT/2π)^λ. Gabor lattice τ_k = T + 2πk/L,
0 ≤ k < d = ⌊LT/2π⌋; Gevrey flat-top window φ with the
integral-of-bump ramp of Part I §1 (all constants port verbatim —
the taper is bandwidth-agnostic).

Per (q, χ): the Gram matrix G_χ = (W_χ(f_k, f_l))_{k,l} of the Weil
Hermitian form against the lattice states, Ĝ_χ := G_χ/(aL²); N_χ(I),
N₀^s-counts as in Part I.

## 2. The hypothesis (all the arithmetic in one box)

**Hypothesis P(λ) (family asymptotics at height T, bandwidth λ).**
As Q → ∞, with avg denoting the W(q/Q)/φ*(q)-weighted average over
the family,

    (P-tr)   avg tr Ĝ_χ = avgN·(1 + o(1)),
    (P-mom)  avg ‖Ĝ_χ‖²_F = avgN·( m_F(λ) + o(1) ),

where m_F is the second-moment functional of §4 evaluated at the
saturated pair-correlation input F(β) = min(|β|, 1):

    m_F(λ) = 1/λ + (2/λ²) ∫₀^λ (λ−β) F(β) dβ.

**Remarks.** (i) P(λ) is a theorem of CLLR *on GRH* for the low-lying
window (their Theorem 2 + Lemma 2); the height-T version is the same
§3 computation with the extra p^{−iτ}-twist carried through — the
diagonal and S_{L₀}-main terms are height-uniform ONLY ON THE
DIAGONAL τ_k = τ_l (amended, round 4): the S_{L₀} saturation entry
at lattice offsets (τ_k, τ_l) is the cross-correlation
(1/2π)∫Φ̂(iu)Φ̂(−i(u+τ_k−τ_l))du · A·Q·log(Q/X) · X^{−i(τ_k−τ_l)}
(unimodular phase; drops in ‖·‖²_F) — quoting ∫|Φ̂|² entrywise off
the diagonal is wrong. Computation: `shift-computation.md` §5.2. (ii) The map of
what is already unconditional inside P(λ) is `gevrey-family.md`
§4e–§4g: the trace (P-tr) reduces to the divisor-counting kernel
(PartII.lean, `congruent_prime_moduli_le`); in (P-mom) the
saturation main term is the S_{L₀} residue at s = 1 — the residue
IDENTITY is hypothesis-free, but its evaluation is ZFS-conditional
via Lemma 5′/(P2′) (round-4 F1; the pre-F1 "unconditional" claim
here was wrong), the
auxiliary-moduli blocks d ≥ E₀ = √X close by the large sieve, and
what remains is the dispersion bookkeeping for the blocks d < √X —
the ALS program, §4g:4(i)–(iv). (iii) P(λ) contains *no zero-side
statement whatsoever*: no positivity of pair sums, no reality of
zeros, no Fejér kernel.

## 3. The theorem

**Theorem** (modular; unconditional zero side)**.** *Fix λ ∈ (1, 2)
and assume P(λ). Then, as Q → ∞,*

    avg N₀^s,χ(T, 2T) ≥ (H₂(λ) − o(1)) · avgN,   H₂(λ) = 1 − 1/(3λ²).

*In particular, under P(λ) for every fixed λ < 2 (with the λ → 2⁻
endgame of §6): at least 11/12 − ε of the low-lying zeros of
primitive Dirichlet L-functions are simple and lie on the critical
line, on average over the family — with no use of GRH anywhere.*

## 4. The certificate arithmetic (proved; Lean-checked at the corners)

The per-character counting inequality (Part I, Lemma 2.2 = the
paper's Prop 4.4(ii), pure linear algebra + Sylvester inertia):

    s₁(χ) ≥ 4 tr Ĝ_χ − 2 N_χ(I′) − ‖Ĝ_χ‖²_F − (tails, §5),

is linear in tr and ‖·‖²_F, so it averages termwise. Under P(λ):

    avg s₁ / avgN ≥ 4 − 2 − m_F(λ) = 2 − m_F(λ).

Evaluating m_F at F = min(|β|,1), λ ∈ [1,2]:

    ∫₀^λ(λ−β)F(β)dβ = ∫₀¹(λ−β)β dβ + ∫₁^λ(λ−β)dβ
                     = (λ/2 − 1/3) + (λ−1)²/2,

    m_F(λ) = 1/λ + 1/λ − 2/(3λ²) + (λ−1)²/λ²,

and the miracle of common denominators:

    H₂(λ) := 2 − m_F(λ) = (3λ² − 1)/(3λ²) = 1 − 1/(3λ²).

Checks: H₂(1) = 2/3 (continuity with Part I's H(1)); H₂(2) = 11/12
(Lean: `certificate_support_two`); H₂′(λ) = 2/(3λ³) > 0 (monotone —
every increment of provable bandwidth buys proportion); H₂(√3) = 8/9.

**No pair data enters (checked 15/8 against the source campaign's
own account).** The certificate above is exactly the c = 2 form of the
rank–trace lemma in the application shape the source run used for ζ —
`n_on^dist(I′) ≥ 4 tr A − 2N(I′) − ‖A‖²_F` (companion volume p. 77,
eq. 4.1) — which uses **no pair data at all**: only tr, N(I′) and
‖·‖²_F. The run states explicitly (p. 77) that its coordinator's
per-pair item, "prove s_j ≥ 1 − o(1) for interior pairs, absorb edge
pairs", "is not needed, and edge pairs require no separate
treatment", and that optimising c instead of fixing c = 2 gains
nothing at the extremal configuration (p. 78). This port carries no
such per-pair or edge-pair argument and none is added: §5.1's pairing
is the χ ↔ χ̄ **block** pairing, a different object (it is what makes
Sylvester applicable to complex characters, and every quantity in the
certificate is additive over it), and §5.2's edge treatment is the
window tail bound, not a per-pair price. Nothing to drop; the check is
recorded so it is not re-opened. Source:
`external-review/anthropic-companion-how-found.pdf` pp. 77–78, notes
in `companion-volume-notes.md` §5.1 — a volume that says of itself
that no text in it was written or edited by a human and that its
mathematics is not independently verified, so it is used here only to
compare bookkeeping, never as a mathematical authority.

**Consistency with Özlük–CLLR.** Their Lemma 9 (on GRH) evaluates the
Fejér-kernel pair sum to (1 + 1/(3α²))·N, whence simple-proportion
≥ 2 − (1 + 1/(3α²)) = 1 − 1/(3α²): *the same function of the same
bandwidth.* The rank–trace certificate with GUE-F input is exactly
the inertia-language rendering of Montgomery's simple-zeros trick —
but it never mentions the ordinates γ, so it does not need them real.
That is the entire GRH-removal on the zero side, and it is not an
analogy: term by term, 4tr − 2N is the (2 − m_ρ)-trick and ‖Ĝ‖²_F is
the kernel pair sum. What inertia *adds* is that the certified zeros
are on the critical line (rank P ≤ s₁ + s₂ lives on the line), which
no Fejér argument sees. (Citation note: the λ-parametrized shape this
port extends is still stated in the current source PDF — v2 dropped
v1's free λ from the main line, but its Remark 6.1 gives the identical
`H(λ) := 2 − 1/λ − λ/3`; see `source-paper-v1v2-diff.md`. All source
numbering used here remains v1's.)

## 5. Tails and interchanges (ports from Part I, bandwidth-doubled) — v0.2 detail

### 5.1 The block structure for complex characters, in detail

Part I's Lemma 2.1 pairs each χ with χ̄: the zero multiset of L(s,χ)
maps under ρ ↦ 1−ρ̄ to that of L(s,χ̄). For real χ the Gram matrix
G_χ is real symmetric on its own; for complex χ the correct object
is the PAIR block G_{χ,χ̄} := diag(G_χ, G_χ̄), which the involution
makes real-symmetrizable: writing J for the intertwining (u_ρ ↦
u_{1−ρ̄}), one has J G_χ J^{-1} = Ḡ_χ̄, so the pair block commutes
with the antilinear symmetry and Sylvester applies to its real form.
The counting inequality then reads per PAIR, and since N, s₁, tr,
‖·‖²_F are all additive over the pair and symmetric under χ ↔ χ̄,
the family average over pairs equals the family average over
characters — no double counting, no loss. (This is implicit in
Part I; made explicit here because at λ ∈ (1,2) the CLLR family
includes complex characters with genuinely complex Gauss-sum
phases; none of them enter the certificate.)

### 5.2 The tail at the doubled constant, in detail

The only λ-dependence: the strip factor X^{1/2} = (qT/2π)^{λ/2}. The
margin requirement is e^{2c_ϱ√(wD₀)} ≥ X^{1/2}(qT)^{ε₀/4}, i.e.

    √(wD₀) ≥ (λ l/2 + (ε₀/4)l)/(2c_ϱ)  ⟹  D₀ = ((λ + ε₀/2) l/(4c_ϱ))² /w.

At λ = 2−δ, c_ϱ = 2/3: D₀ ≈ (3(2−δ)/8)² l² ≤ 0.57 l² — four times
Part I's 0.14 l², still O(l²). The window bookkeeping (paper's
(4.6)): error O(D₀ l) = O(l³) against main T·l — harmless for
T = (log Q)^{2+ε₀} PROVIDED ε₀-uniformity: the constant in O(D₀ l)
grows like λ² ≤ 4, absorbed. Conclusion: T = (log Q)^{2+ε₀} suffices
for ALL λ < 2 with one fixed ε₀ — no λ-dependent height needed.
(CLLR use (log Q)^6 ≤ T for their §5-argument; our certificate needs
only the trace/moment inputs, so the milder window stands. If P(λ)
is ever proven with their T-range, the theorem inherits it — the
certificate is T-agnostic above (log Q)^{2+ε₀}.)

### 5.3 Uniformity ledger for the endgame

λ(Q) = 2 − 1/loglog Q requires all o(1)-errors uniform on
λ ∈ [1+η, 2−η'] with η' → 0 slowly. Zero-side items: (i) tail
constants — polynomial in λ (D₀ ∝ λ², C_ϱ λ-free) ✓; (ii)
archimedean — λ-free ✓; (iii) certificate arithmetic — H₂ smooth,
H₂′ bounded on compacta ✓; (iv) interchanges (Part I App. C) —
λ enters only through L = λl in the Gabor lattice spacing;
Fubini/dominated convergence hypotheses are monotone in L ✓. The
single genuinely λ-sensitive input is P(λ) itself; the theorem
statement therefore demands P(λ) with errors uniform on compacta,
which the Lemma-D budget Q^{1+ε}/C provides if proven (it is
λ-uniform below 2−δ by construction).

## 5′. Original v0.1 section (superseded by the above)

The only λ-sensitive constant on the zero side is the strip factor in
the Gevrey tail (Part I, Lemma 2.4): off-line zeros contribute
X^{1/2} = (qT/2π)^{λ/2} ≤ Q^{1−δ/2+o(1)} at λ = 2−δ, beaten by
e^{2c_ϱ√(wD₀)} for

    D₀ = (λ l/(4 c_ϱ))² (1+ε₀/4)²,   l = log(qT/2π),

i.e. the same D₀ ≍ l² with the constant multiplied by (λ/1)² ≤ 4 —
still D₀·l = o(T l) for T = (log Q)^{2+ε₀}. Every other ingredient of
Part I §2 (block structure Lemma 2.1 — the ρ ↦ 1−ρ̄, χ ↔ χ̄ pairing
handles complex characters; the rank–trace Lemma 2.2; the archimedean
uniformity Appendix B; the interchanges Appendix C) is
bandwidth-agnostic and ports verbatim. So the zero side of the
Theorem is *complete* given Part I's §2 at the doubled constant.

## 6. The λ → 2⁻ endgame

H₂ is continuous with H₂(2) = 11/12, so exactly as in Part I: choose
λ(Q) = 2 − 1/loglog Q; if P(λ) holds for every fixed λ < 2 with
errors uniform on compacta of (1,2) — which the §4g bookkeeping
target provides, its budget Q^{1+ε}/C being λ-uniform below any fixed
2−δ — then avg-proportion ≥ 11/12 − O(1/loglog Q). No new idea.

## 7. Status ledger

| Piece | Status |
| --- | --- |
| Certificate arithmetic, H₂ = 1 − 1/(3λ²) | proved here; endpoints + 11/12 Lean-checked |
| Per-χ inertia blocks, rank–trace | Part I §2.1, ports verbatim |
| Gevrey tail at λ < 2 | Part I §2.3 with (λ)²-constant, same T |
| Consistency with Özlük–CLLR Lemma 9 | exact — same function 1 − 1/(3α²) |
| (P-tr) | unconditional in skeleton (divisor kernel, PartII.lean) |
| (P-mom): saturation main term | ZFS-conditional via Lemma 5′/(P2′) (round-4 F1: CLLR Lemma 5 is RH-strength as stated); residue identity itself hypothesis-free |
| (P-mom): blocks d ≥ √X | unconditional (large sieve, §4g:1) |
| (P-mom): blocks d < √X | **open — the dispersion program §4g:4** |

The theorem turns the remaining work into a single, purely
prime-side, GRH-free analytic-number-theory statement. The zero side
is done.

**Status update (Aug 13 evening).** The prime-side hypothesis P(λ)
has been driven to a precise frontier: see
`part2-dispersion-draft.md` — Lemma D (the single remaining open
statement), the completed CLLR↔CIS ledger, the measured GO at the
k = 1 choke point, and the FOUR-WALL MAP (§7–§8 there): every known
route fails at an exactly identified wall (large-sieve crossover /
power-vs-log density wall / prime-pair-correlation wall / L′/L pole
field), the walls form a closed cycle, and the last candidate exit
(aggregate-level Kloosterman) is locked by the fixed-residue
restriction of all known power-saving dispersion. Lemma D is open
beyond current technology; this theorem therefore stands as the
clean conditional formulation, and the map as the honest frontier.
LATER THE SAME NIGHT the frontier sharpened further: sufficiency
reduces to the one-line statement (♦♦) (threshold η > 2 − 2/λ,
corrected after review), whose proof is quasi-RH-hard; the
positive product is Theorem S (`strip-theorem.md`) — a strip
hypothesis far weaker than GRH yielding H₂(λ) simple-and-on-line.
Current authoritative state: dispersion-draft §§9–10 + strip-theorem
v0.5.
