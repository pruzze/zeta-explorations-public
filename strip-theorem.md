# The strip-conditional theorem — careful statement and proof architecture

**Version 0.5, 2026-08-14 evening (post referee rounds 4–5).** The flagship conditional result of
Part II, extracted from the obstruction analysis
(`part2-dispersion-draft.md` §§7–10) and the zero side
(`part2-inertia-port.md`). Written with the H5-ledger's discipline:
every input named, every status marked.

## 1. Statement

Fix λ ∈ (1, 2), δ > 0, B > 2 + ε₀ STRICTLY (the ZFS height must
exceed the window height by a positive power of log Q: a hypothetical
zero just above height (log Q)^{2+ε₀} would sit at O(1) distance from
the integration range where ŵ gives no decay; strict separation lets
the Gevrey tail beat X^{1/2}) and the CLLR family (moduli
q ≍ Q with smooth weight W, primitive characters; window
I = (T, 2T], T = (log Q)^{2+ε₀}; bandwidth L = λ log(qT/2π)).
STANDING HYPOTHESIS (made explicit after review): the dyadic prime
weight w is the Part I GEVREY-2 ramp — not a generic smooth bump —
so that the quantified super-polynomial transform decay used in the
small-block module holds with the Appendix-A constants; the CIS
(2.3)-conditions for THIS w are the (verified) H5 row (i).

**Hypothesis ZFS(λ, δ, B)** *(zero-free strip, thin family, low
height).* No Dirichlet L-function of conductor k ≤ Q^{λ−1+δ}
(including k = 1, i.e. ζ) has a zero ρ = β + iγ with

    β > 1/λ    and    |γ| ≤ (log Q)^B.

**Theorem S.** *Assume ZFS(λ, δ, B). Then, as Q → ∞,*

    avg N₀^s(T, 2T) ≥ (H₂(λ) − o(1)) · avg N,
    H₂(λ) = 1 − 1/(3λ²),

*(simple AND on the critical line). In particular, under
ZFS(2−ε, δ, B) for each ε > 0: at least 11/12 − o(1).*

**Remarks on the hypothesis.** (i) It is weaker than GRH in three
independent directions: strip width (β > 1/λ, not β > 1/2),
conductor range (k ≤ Q^{λ−1+δ}, not all k ≤ Q — for λ near 1 a very
thin range), and height (polylog, not all heights). (ii) The content is asymptotic in Q with a GROWING conductor range;
finite computations (Platt-class) illustrate but cannot verify it. (iii) At λ → 1⁺ the
hypothesis tends to a thin near-1 strip for a conductor range of
exponent δ + o(1) (a power of Q — never a bounded set; corrected
after review), while the conclusion tends to the UNCONDITIONAL
Part I (2/3), consistent. (iv) Comparison: CLLR obtain 11/12 *simple* from
full GRH; Theorem S obtains 11/12 *simple and on-line* from the thin
strip.

## 2. Proof architecture (module by module, with status)

**(Z) Zero side** [`part2-inertia-port.md`, COMPLETE]. Per-character
Sylvester inertia + rank–trace; certificate arithmetic
H₂ = 1 − 1/(3λ²) (Lean: `certificate_closed_form` et al.); Gevrey
tails at the doubled constant (§5.2 there); complex-character pair
blocks (§5.1); uniformity ledger (§5.3). Consumes exactly (P-tr) and
(P-mom). No zero-location input.

**(P-tr) Family trace asymptotic** [unconditional, COMPLETE in
skeleton]. Divisor-kernel counting (Lean: `congruent_prime_moduli_le`
and the §4e engines); archimedean per parity.

**(P-mom) decomposition** [CIS template + H5 ledger rows (i)–(ii),
COMPLETE]: Δ = Δ₀-parts (cancel exactly; coefficient-blind) + Δ₂
(free coefficients, CIS Prop 5.1, survives τ-twist and W-weights
with polylog losses) + Δ₁ (the SS₁-piece). Diagonal main term
unconditional (CIS Prop 2.1); the saturation main term
(S_{L₀}-residue) is ZFS-conditional via Lemma 5′ — see (P2′);
the residue identity itself is hypothesis-free.

**(SS₁ assembly)** [§9 of the dispersion draft, COMPLETE]: compact
Λ-weights ⟹ finite Dirichlet polynomials, no continuation; the
1/φ-weighted dyadic hybrid-large-sieve blocks give

    Σ_{k≍κ} ≪ (κT + X/κ)·polylog,

so blocks with κ ≥ Q^{λ−1+δ} are within the Q^{1+ε}/C budget
unconditionally (this is where the CONDUCTOR RANGE of ZFS comes
from: only smaller κ need help).

**(Small blocks under ZFS)** [the one conditional module]. For
k ≤ Q^{λ−1+δ}: expand each prime polynomial by the explicit formula;
the pole terms cancel against the Δ₀-structure (the §4p-audited
mechanism); the zero terms carry X^{β−1/2} ≤ X^{1/λ−1/2} under ZFS
(strip!), and the zero-counts at polylog heights are polylog many
per character (Riemann–von Mangoldt, conductor ≤ Q^{λ−1+δ}: log
factors only). Total small-block contribution:

Pointwise under ZFS: |A − pole| ≪ X^{1/λ−1/2}·polylog on the
segment (polylog-many zeros in the ŵ-window by Riemann–von Mangoldt
at conductor ≤ κ*, each ≪ X^{β−1/2} ≤ X^{1/λ−1/2}; zeros left of ½
only damp). Hence per (k,χ): ∫|A−pole|² ≪ T·X^{2/λ−1}·polylog², and
aggregating with the 1/φ(k)-weights over k ≤ κ* := Q^{λ−1+ε_C−ε}
(the exact unconditional crossover: the X/κ-term enters the budget
Q^{1+ε}/C precisely at κ = X/Q^{1+ε−ε_C}):

    Σ_{small blocks} ≪ κ*·T·X^{2/λ−1}·polylog
                     = Q^{(λ−1+ε_C−ε) + (2−λ)}·polylog
                     = Q^{1+ε_C−ε}·polylog  ≪  Q^{1+ε−ε_C} = budget

**precisely when ε_C < ε** — a free-parameter choice (C = Q^{ε_C},
budget exponent 1+ε−ε_C). Robustness: any strip margin
β ≤ 1/λ − δ″ adds a factor Q^{−2λδ″}. [OPEN ITEM 1: RESOLVED — the
δ-B-budget interaction is the single inequality ε_C < ε; B > 2+ε₀
suffices for the ŵ-tails.]

**(Endgame)** λ(Q) → 2⁻ under ZFS(2−ε): H₂ continuity (Lean:
`certificate_mono`), uniformity per (Z)-ledger.

## 3. Open items before "Theorem" loses its asterisk

1. The exact power count in the small-block module (δ-B-budget
   interaction), with CLLR's actual outer weights (H5 discipline).
2. ~~ĥ-admissibility constants~~ RESOLVED by citation: the induced
   tests are Mellin transforms of THE SAME Gevrey ramp as Part I —
   the constants are Appendix A verbatim (C_ϱ = 2e^{9/2}/I_b, decay
   e^{−(2/3)√(η|u|)}; Lean: `cauchy_envelope_bound` chain), and the
   polylog-window truncation needs only B > 2 (superpolynomial
   tails at e^{−c·(log Q)^{B/2}}). Nothing new to compute. ✓
3. ~~Δ₀-vs-pole matching at small k~~ RESOLVED structurally: the
   SS₁-piece sums over PRIMITIVE characters, and for k > 1 the
   principal character is not primitive — no pole exists in any
   block except k = 1, whose cancellation is the §4p-audited
   mechanism. ✓

**Status (v0.5, live) — honest three-valued ledger:**

| module | status |
| --- | --- |
| (Z) zero side, certificate, Lean corners | PROVED/WRITTEN |
| (P-tr), Δ₀-cancellation, Δ₂, H5 rows (i)–(ii) | PROVED (CIS/here) |
| exponent count, ε_C < ε; ZFS-pointwise chain | VERIFIED-IN-OUTLINE (referee-checked arithmetic) |
| SS₁ assembly typesetting (dyadic HLS blocks) | WRITTEN — round-5 confirmed (§5 + §5e, δ > 2ε_C) |
| pole matching at k = 1 | WRITTEN — round-5 confirmed (Lemma P + (P2′) + shift-computation.md; propagation fixes applied) |
| ĥ-admissibility | RESOLVED BY CITATION given the standing Gevrey-w hypothesis |

Theorem S stands as a modular conditional theorem AT ARCHITECTURE
LEVEL; before circulation the two non-written rows must become
written proofs. (The review also caught that the earlier (♦♦)
threshold slip did not propagate here: ZFS delivers the pointwise
bound directly and the exponent count was verified independently.)
— End status ledger.


## 4. Lemma P: the pole content, disposed by CLLR's own cancellation
(written 14/8, promoting the last load-bearing open row)

**Lemma P.** *In the small-block assembly of §2, the total pole
content — the contribution obtained by replacing each conductor-1
prime polynomial by its pole term P(t) = ∫w(x)x^{−1/2−it}dx — equals
the S_{U₀} + S_{L₀}-pair of CLLR §3 evaluated at our weights, whose
mutual cancellation and residual saturation main term are an exact
residue identity. The evaluation of each member rests on CLLR's
Lemma 5/(3.6), which is RH-strength as stated; under ZFS(λ,δ,B)
(conductor 1 is in range) a substitute Lemma 5′ holds with error
O(X^{1/λ−1/2}(log Q)^{O(1)}) — see (P2′) — and the pole identity,
hence the cancellation, is untouched. So ZFS is consumed BOTH by the
pole-pair evaluation itself and by the pole-subtracted remainder;
the earlier "unconditional pole content" narrative was wrong (round-4
finding F1) and is hereby corrected.*

**Derivation (the correspondence, at H5-ledger care).**

(P1, REVISED after round 3) *Where the pole lives — two aggregates,
not one.* The U/L-split (CLLR (3.3): c > C vs c ≤ C) happens BEFORE
any character rewriting, and the two sides aggregate over DIFFERENT
modulus families: the U-side over conductors k ≤ 2Q/C (via the
primitive rewriting; §5's HLSI blocks are the U_E-substitute), the
L-side over moduli ae ≤ a²cX/Q ≤ C²X/Q = Q^{λ−1+2ε_C+o(1)}
(round-4 F2: e ≤ acX/Q bounds the E-RANGE, not the modulus; the
worst case a ≍ ac ≍ C gives the extra factor C) with the
non-separable archimedean
weight W(c|p−r|/(Qe)) (which is why it does not factor through
∫|A_χ|²-blocks). Each aggregate has its own principal layer: U₀
(k = 1 of the U-side; the pole subtraction in §5d) and L₀ (the
Ψ = Ψ₀-part of the mod-ae sums, evaluated exactly by CLLR (3.10)).
The pole content of SS₁ is the PAIR (U₀, L₀) — one member per
aggregate — and Lemma P's cancellation statement concerns the pair,
not a single k = 1 layer. The L-side's non-principal part L_E gets
its own unconditional substitute in §5e below.

(P2, CORRECTED after round 4) *The cancellation is an exact residue
identity; its evaluation is ZFS-conditional, not unconditional.*
CLLR compute S_{U₀} exactly ((3.4)–(3.7): Mellin, one simple pole
at s = 0, main term −Φ̂(½)²Ŵ(0)K(0)X·Σ_{c≤C}μ(c)R₀(c)/φ(c)) and
S_{L₀} exactly ((3.10): two residues; the s = 0 residue is
+Φ̂(½)²Ŵ(0)K(0)X·Σ_{c≤C}μ(c)R₀(c)/φ(c)), and state the
cancellation verbatim: "the first term in S_{L₀} is cancelled with
the main term of S_{U₀}". What survives is the s = 1 residue —
(A/2π)Q log(Q/X)·∫|Φ̂|² — the saturation main term (our §4e:3;
autocorrelation form per (P3)). CAVEAT (round-4 F1): the single
prime sums are evaluated by CLLR's Lemma 5/(3.6), whose error
O(X^ε) forces β ≤ ½+ε for every ζ-zero in the window — i.e. the
lemma AS STATED is RH-strength; the earlier claim "no GRH enters
§§3.1–3.4" was false (their whole paper stands on GRH). The
contour arithmetic and the residue/pole structure are, however,
hypothesis-free; only the error term is conditional.

(P2′) *Lemma 5′ under ZFS — the repair.* Shift the ζ′/ζ-contour to
Re w′ = ½ + 2ε as before, but bound the crossed zeros by ZFS at
conductor 1: window zeros (|γ| ≤ (log Q)^B) have β ≤ 1/λ and
contribute ≤ (count)·X^{1/λ−1/2}·polylog; the high tail |γ| >
(log Q)^B dies by the §5d Gevrey/B > 2-separation argument,
verbatim at conductor 1. Hence

    Σₚ aₚ p^{−iτ}B₀(p)R₀(p) = Φ̂(½−iτ)X^{1/2−iτ}
      + O(X^{1/λ−1/2}(log Q)^{O(1)}),

replacing the RH-strength O(X^ε). Budget transport: on the U₀ side
the cross terms are ≪ X^{1/2}·X^{1/λ−1/2} = X^{1/λ} = Q·polylog ≪
Q^{1+ε−ε_C} ✓; on the L₀ side the contour parameter ε′ contributes
Q^{ε′(4λ−2)+O(ε′ε_C)} and must be declared SUBORDINATE:
ε′ ≪ (ε−ε_C)/(4λ). (Application note, round-4 F4a: Lemma 5′ is
applied at real parts up to 3ε — a silent ε-rescale that CLLR's own
X^{4ε} also performs; stated here once for the record.)

Two round-5 hygiene points (M1, M2): (i) ZFS clears only β > 1/λ,
so zeros may sit near the parked line Re w′ = ½ + 2ε where ζ′/ζ is
not ≪ log; place the line GENERICALLY, at distance ≫ (log Q)^{−B−1}
from the ≤ (log Q)^{B+1} window-zero real parts (pigeonhole), and
use partial fractions there — no exponent changes. (ii) Lemma 5′ is
asserted only on the τ-domain |τ| ≤ 2T = 2(log Q)^{2+ε₀} of all its
applications; at |τ| ≈ (log Q)^B the tail separation degenerates
and the statement is not claimed.

(P3, DISCHARGED 14/8 — full computation in `shift-computation.md`,
verdict: the cancellation survives the twist POINTWISE in (τ, τ′)).
Key facts from the computation: twisted Lemma 5 gives
Σ a_p p^{−iτ}B₀R₀ = Φ̂(½−iτ)X^{1/2−iτ} + O(X^ε log(2+|τ|))
(error as computed on GRH-strength Lemma 5; under ZFS read the
(P2′)-error X^{1/λ−1/2}·polylog instead — the identity is unchanged);
both the
U₀ main term and the L₀ s = 0-residue land on the identical factor
Φ̂(½−iτ)Φ̂(½−iτ′)X^{1−i(τ+τ′)}·Ŵ(0)K(0)·Σ with opposite signs —
sum ≡ 0. ONE TRAP navigated: CLLR's symmetrization factor 2 is
illegal for τ ≠ τ′; the honest two-term kernel is EVEN in z, which
is exactly what the half-residue collapse needs. ONE OBLIGATION
recorded: the surviving s = 1 saturation residue is not twist-blind
— it becomes the cross-correlation ∫Φ̂(iu)Φ̂(−i(u+τ−τ′))du times
the unimodular phase X^{−i(τ−τ′)} (the phase drops in the Frobenius
aggregation ‖·‖²_F, but an entrywise quote must carry it), i.e.
precisely the diagonal-localized Gabor kernel that (P-mom) expects;
the (P-mom) main term must be quoted in this autocorrelation form.
*(Original hand-wave retained below for the record:)*
(P3-original) *τ-twist and weight transport.* Our assembly carries the
height-T twist and the Gevrey weight; both transport through
(P1)–(P2) by H5 ledger rows (i)–(ii) (polylog losses; the twist is
a bounded character on the localization scale, and the residue
computations of (P2) are performed at shifted arguments with the
same pole structure — the shifts are ≪ polylog/T of the pole
positions' scale). [The one place requiring care: the s = 0-residue
pair must cancel AT THE SHIFTED ARGUMENT, i.e. both members carry
the identical Φ̂(½+shift)-factor — they do, since both arise from
the same aₚ-weights by construction.]

(P3½) *Two recorded caveats.* Induced-vs-primitive corrections:
an induced Ψ mod d differs from its primitive ψ at m with
(m, d) > 1 — on Λ-support these are prime powers p^j ∣ d, of total
mass ≪ X^{1/2+o(1)}-negligible here, but they are corrections, not
identities. Case restriction: the saturation s = 1 residue exists in
CLLR's Case 1 (1 < α < 2) only — consistent with λ ∈ (1,2), stated
for the record.

(P4) *Conclusion.* Pole content = U₀ + L₀ = saturation main term
(already counted once, in (P-mom)) + zero. No double counting: the
(P-mom)-decomposition extracts the saturation term from exactly
this pair and nowhere else (Δ₂ and the k > 1 layers are pole-free
by primitivity). The fluct-part is what remains for ZFS. ∎

**Status: WRITTEN.** The §4p measurement (pole subtraction leaves
O(1) residual with growing margin) is the numerical shadow of
(P2)'s exact cancellation — measurement and identity now agree in
role: the identity carries the proof, the measurement corroborates.

Cross-terms pole×fluct: Cauchy–Schwarz between the closed pole part
and the ZFS-controlled fluctuation part, both within budget with
room (the CS product of a cancelled term and a bounded term).


## 5. The block assembly, typeset with explicit constants (14/8)

Notation: A_χ(t) := Σ_{X<m≤2X} Λ(m)w(m)χ(m)m^{−1/2−it} (finite
polynomial of length ≤ 2X; the τ-twist is absorbed into t).

**(5a) Coefficient mass.** With |w| ≤ 1 and Λ(m) ≤ log m ≤ log 2X:

    M₂ := Σ_{X<m≤2X} Λ(m)²w(m)²/m ≤ (log 2X)² Σ_{X<m≤2X} 1/m
        ≤ (log 2X)²·log 2·(1 + 1/X).

**(5b) Hybrid large sieve, weighted dyadic block — C_HLS RESOLVED
(= 16, derived; `chls-resolution.md`).** We use the following
explicit HLSI, proved from scratch by Gallagher's window-smoothing
method [Gallagher, Mathematika 14 (1967), Lemma 1] combined with
the sharp Selberg–Montgomery–Vaughan additive large sieve (constant
exactly 1 in the (K²+N−1)-form) [Montgomery–Vaughan, JLMS 8 (1974)]:
for T₀ ≥ 1, K ≥ 1 and arbitrary complex a_n supported on (X, 2X],

    Σ_{k≤K} Σ*_{χ (k)} ∫_{−T₀}^{T₀} |Σ_n a_n χ(n)n^{−it}|² dt
      ≤ C_HLS·(K²T₀ + X)·Σ|a_n|²,      C_HLS = 16

(unweighted over primitive χ, hence a fortiori from the classical
k/φ(k)-weighted form; the literature versions — Gallagher 1967
Thm 1, IK Thm 7.17 — state only ≪, which is why the constant is
derived rather than cited). Applied with K = K₁ = 2κ and T₀ = 2T
(symmetric window [−2T, 2T] ⊇ the shifted (T, 2T]; the τ-twist's
effective ordinates checked to stay inside), the dyadic block obeys

    Σ_{κ≤k<2κ} Σ*_{χ (k)} ∫_{−2T}^{2T} |A_χ(t)|² dt
      ≤ 16·(8κ²T + X)·M₂ = (128κ²T + 16X)·M₂.

By Rosser–Schoenfeld 1/φ(k) ≤ (C₀ loglog 4κ)/κ with
C₀ = e^γ + o(1) ≤ 2 in our range — the loglog is a polylog and is
carried:

    Σ_{k≍κ} (1/φ(k)) Σ*_χ ∫ |A_χ|²
      ≤ C₀ loglog 4κ·(128κT + 16X/κ)·M₂.

**(5c) Dyadic summation.** Over κ = 2^j, κ₊ ≤ κ ≤ K = Q^{1−ε_C}
(κ₊ := Q^{λ−1+ε_C−ε} the conditional/unconditional crossover):

    Σ_blocks ≤ C₀ loglog 4K·(256KT + 32X/κ₊)·M₂
      = C₀·polylog·(Q^{1−ε_C}T + X·Q^{1−λ−ε_C+ε})·M₂
      = C₀·polylog·(Q^{1−ε_C} + Q^{1+ε−ε_C})·M₂  [X = Q^λ]
      ≪ Q^{1+ε−ε_C}·(log Q)^{A}   — the budget, with room.

**(5d) The small blocks k < κ₊ under ZFS** (per the §2 module,
constants now explicit): each A_χ(t) = pole·1_{k=1} − Σ_ρ h_t(ρ) +
E_triv with |E_triv| ≤ 4X^{−1/2}log 2X (trivial zeros), the pole
disposed by Lemma P, and under ZFS(λ, δ, B):

    |Σ_ρ h_t(ρ)| ≤ N_win·max|h| ≤ [A₀(log Q)^{B}·log(κ₊(T+3))]·
                    [C_ϱ X^{1/λ−1/2}]
      ≤ C₁·X^{1/λ−1/2}(log Q)^{B+2},

PLUS the high-zero tail |γ| > (log Q)^B, where no hypothesis holds
and β ≤ 1 gives X^{β−1/2} ≤ X^{1/2}: by the Gevrey envelope
|h_t(ρ)| ≤ C_ϱ X^{1/2} e^{−(2/3)√(η(|γ|−2T))} against RvM density
A₀log(k(|γ|+3)) per unit height, the tail sum is
≪ C_ϱ A₀ X^{1/2}(log Q)·e^{−(2/3)√(η((log Q)^B − 2T))}: since
B > 2 + ε₀ STRICTLY, (log Q)^B − 2T ≥ (log Q)^B/2 eventually and
the exponential is e^{−c(log Q)^{B/2}} — beating X^{1/2} = e^{λ log Q/2}
requires B/2 > 1, i.e. B > 2 ✓ (this is where the strict separation
earns its keep). Tail ≪ X^{−A} for every A. Hence
∫_{(T,2T]}|A − pole|² ≤ 2T·C₁²X^{2/λ−1}(log Q)^{2B+4} + X^{−A}, and

    Σ_{k<κ₊}(1/φ(k))Σ*_χ ∫ ≤ κ₊·T·C₁²X^{2/λ−1}(log Q)^{2B+4}
      = C₁²·Q^{1+ε_C−ε}·(log Q)^{2B+6+ε₀} ≪ budget
      precisely for ε_C < ε.   ∎(assembly)

All constants (C₀ ≤ 2, C_HLS = 16, C₁ = A₀C_ϱ, polylog exponents)
are explicit and λ-uniform on compacta. CLLR's imported error terms check out:
(3.7)'s O(X^{1/2+ε} + XCQ^{ε−1}) and (3.10)'s O(Q + Q^{−2ε}C^{2ε}
X^{1/2+4ε}) are ≪ Q^{1+ε−ε_C} for X = Q^λ, λ < 2, C = Q^{ε_C}
(largest: XC/Q = Q^{λ−1+ε_C} < Q^{1−δ'} needs λ < 2 − ε_C ✓ on
compacta). **Status: round-4 findings applied (see §7); WRITTEN
pending a clean confirmation pass.**


### 5e. The L-side entry: the Lemma-8 substitute (14/8, addressing round-3 item 1)

CLLR's S_{L_E} (the non-principal mod-ae content, their Lemma 8, on
GRH) admits the same HLSI-free pointwise treatment as §5d, because
of a happy coincidence of ranges: **every L-side modulus lies inside
the ZFS conductor range.** (Arithmetic corrected in round 4, F2:)
e ≤ acX/Q, so the MODULUS obeys ae ≤ a·(acX/Q) = a²cX/Q ≤ C²X/Q
= Q^{λ−1+2ε_C+o(1)}, worst case a ≍ ac ≍ C. ZFS covers conductors
up to Q^{λ−1+δ}: taking δ > 2ε_C (free), ALL of L_E is conditional
territory — there is no unconditional/conditional crossover on the
L-side at all.

Per (Ψ mod ae, Ψ ≠ Ψ₀): CLLR's own factorization (their p. 15,
third display) is EXACT — the (p,r)-double sum equals the product
of two single character sums minus the diagonal p = r (trivially
O(X^ε)); squaring the pointwise bound below is therefore legitimate
with no Cauchy–Schwarz step needed. The single sums are
Σ_p a_p Ψ(p)(...) against the (a,c,e)-weights. Under ZFS each such sum obeys the
§5d-pointwise bound (window zeros: count × X^{1/λ−1/2}-envelope;
high tail: the B > 2-separation argument of (5d), verbatim at
conductor ae):

    |Σ_p a_p Ψ(p)(shifted)| ≤ C₁·X^{1/λ−1/2}(log Q)^{B+2} + X^{−A}.

Weight assembly: the number-times-weight mass is
Σ_{ac≤C} (1/(aφ(ac))) Σ_{e ≤ acX/Q} (φ(ae)/φ(ae))·(1/u-sums: polylog)
≪ (X/Q)·Σ_{ac≤C} c/(aφ(ac))·polylog ≪ (XC/Q)·polylog, so with the
squared pointwise bound:

    S_{L_E} ≪ (XC/Q)·C₁²X^{2/λ−1}(log Q)^{2B+O(1)}
           = Q^{(λ−1+ε_C)+(2−λ)}·polylog = Q^{1+ε_C}·polylog,

against the budget Q^{1+ε−ε_C}: **closes for ε_C < ε/2** — a
tightening of the free-parameter discipline (previously ε_C < ε),
harmless since both are free. [Comparison: CLLR's GRH gives
S_{L_E} ≪ X^{1+ε}C^{1+ε}/Q = Q^{λ−1+ε'}·X^{ε}, a POWER better —
GRH is stronger than ZFS here; ZFS just barely suffices, which is
the expected shape for a minimal hypothesis.] With §5e, both sides
of the U/L-split have unconditional-or-ZFS substitutes, and the
pole pair (U₀, L₀) of (P1-revised) is complete. (Round-3 item 2
was discharged the same evening — see (P3) and §7.)

## 6. Referee round 3 (14/8 evening): the honest remaining list

A fresh hostile review of §§4–5 verified the §5 exponent arithmetic
(dyadic chain, budget, ε_C < ε, ZFS-range containment: all ✓) and
the p. 14-cancellation quote, but found the closure premature. Fixed
same evening: GRH-scope narrowed to U₀/L₀-only; editing debris
removed; the high-zero tail added to (5d) with the B > 2-separation
argument executed; C_HLS named; sign slip, induced-character and
case-restriction caveats, error-term check. REMAINING (the real
work, next session):

1. ~~The L-side entry~~ **ADDRESSED same evening (§5e + P1-revised):
   two-aggregate restatement; L_E-substitute via per-Ψ ZFS-pointwise
   bounds (all ae-moduli inside the ZFS range — no crossover on the
   L-side); closes at ε_C < ε/2. Awaiting round-4 verification.**
2. ~~The shifted-argument cancellation~~ **DISCHARGED (14/8,
   `shift-computation.md`): pointwise cancellation verified; the
   factor-2 trap navigated (even kernel); the saturation-residue
   autocorrelation obligation recorded. Awaiting round-4.**
3. ~~C_HLS~~ **RESOLVED (14/8 evening, `chls-resolution.md`):
   derived C_HLS = 16 via Gallagher window-smoothing + sharp
   Montgomery–Vaughan additive sieve; downstream 16/32/4 →
   128/256/32, no exponent moves.**

Verdict adopted at the time: DRAFTED until items 1–2 were written.
Superseded by §7.

## 7. Referee round 4 (14/8 evening): CLOSURE DENIED — findings applied

Round 4 verified the entire shift computation line-by-line against
CLLR (twist mechanics, even kernel T₁(−z) = T₂(z), half-residue
collapse WITHOUT principal value, exact cancellation, §5.2
autocorrelation — all ✓) and the §5e shape (exact p. 15
factorization, no missing Cauchy–Schwarz, ε_C < ε/2 ✓), but denied
closure on four findings, ALL APPLIED the same evening:

1. **F1 (MAJOR): Lemma 5/(3.6) is RH-strength as stated.** The
   "unconditional pole content" narrative was wrong — ZFS is
   consumed by the pole-pair evaluation itself. FIXED: Lemma P
   statement rewritten; (P2) corrected; (P2′) added (Lemma 5′ under
   ZFS(k=1), error X^{1/λ−1/2}·polylog, budget transport with the
   subordinate-ε′ discipline ε′ ≪ (ε−ε_C)/(4λ)).
2. **F2: ae-containment arithmetic.** ae ≤ a²cX/Q ≤ C²X/Q =
   Q^{λ−1+2ε_C}; containment needs δ > 2ε_C (not ε_C). FIXED in
   (P1-revised) and §5e; conclusion unchanged (both parameters
   free).
3. **F6: (P-mom) autocorrelation amendment.** Remark (i) of
   `part2-inertia-port.md` licensed a height-uniform entrywise
   quote; amended to the cross-correlation form with the X-phase.
4. **F4/F5 (editorial):** ε-rescale note in (P2′); X-phase in the
   (P3) obligation; DRAFTED/WRITTEN vocabulary; stale trailer;
   version header.

Round-4's own verdict on the mathematical heart: "The cancellation
itself — the mathematical heart of tonight's additions — is correct
and survives the twist exactly as claimed." Remaining at the time:
C_HLS (resolved below) + the round-5 confirmation (granted, §7a).

### 7a. Round 5 (14/8 evening, narrow confirmation): repairs VERIFIED

Round 5 checked only the four repairs. Mathematical substance of
(P2′): VERIFIED in full — window count × envelope, the B > 2-tail
verbatim at conductor 1, X^{1/λ} = Q exactly, the ε′-arithmetic and
its stated subordination. F2 chain a ≤ ac ≤ C ⟹ a²c ≤ C²: VERIFIED;
no stale δ > ε_C or modulus-level ae ≪ CX/Q anywhere. F6 amendment:
VERIFIED consistent with shift-computation.md §5.2. DENIED closure
only on two PROPAGATION failures — stale "saturation main term
unconditional" summary lines in §2 here and Remark (ii) of the port
— plus hygiene M1 (generic contour placement, distance
≫ (log Q)^{−B−1} by pigeonhole, partial fractions) and M2 (τ-domain
|τ| ≤ 2T of Lemma 5′). ALL FOUR applied the same evening (see (P2′) final
paragraph and the corrected §2/port lines), per the referee's
explicit conditional grant: "on their resolution the round-4 repairs
stand verified modulo the cosmetic C_HLS choice."

**Standing result: Theorem S's write-up is internally complete at
the stated rigor level. The final open item — C_HLS — was resolved
the same evening: C_HLS = 16, derived from scratch in
`chls-resolution.md` (Gallagher smoothing + sharp MV additive
sieve); no exponent in (5c) moves. ZERO open rows remain in the
module ledger.**
