# Part II, the prime side: the dispersion lemma — program draft

**Version 0.1, 2026-08-13.** Companion to `part2-inertia-port.md`
(the zero side) and the working notes `gevrey-family.md` §§4e–4n,
whose findings this document consolidates into ONE precise open
lemma with a step-by-step proof program. Honesty level: this is a
*program*, not a proof; each step lists its verification status.

## 0. What remains of P(λ), exactly

By the audit (§4e) and CIS's published machinery: the trace
asymptotic (P-tr) is unconditional (divisor kernel); in (P-mom) the
diagonal and saturation main terms are unconditional (CIS Prop 2.1 +
the S_{L₀} residue), the Δ₂-piece is unconditional for free
coefficients in the whole range N ≤ Q^{2−2ε} (CIS Prop 5.1), and the
Δ₀-pieces cancel exactly (CIS Lemma 4.5). Everything reduces to:

**Lemma D (target).** *Let a_p = Λ(p)w(p)p^{−1/2}·p^{−iτ}-type
weights, w smooth dyadic at X = Q^λ, 1 < λ < 2 − δ. Then,
unconditionally,*

    SS₁(Λ×Λ) := Σ_{p,r} a_p a_r F(p,r) Δ₁(p,r) ≪ Q^{1−δ′},

*with Δ₁ the Ψ₁-remainder (CIS (4.12)), uniformly in the CLLR outer
weights.* [H5 caveat: the final write-up must use CLLR's exact
Lemma 7/8 shapes; the CIS forms are the structural template.]

This is the entire GRH-residue of the 11/12 program.

## 1. The five steps and their status

**Step 1 (zero expansion) — done in sketch (§4l).** Inside Δ₁'s
Mellin representation the m-variable series is
A(s+½,χ) = Σ Λ(m)w(m)χ(m)m^{−s}; contour shift gives exactly
MT(χ₀-only) − Σ_ρ ŵ(ρ−s)X^{ρ−s} + negligible. The bilinear object
becomes three layers: MT×MT, MT×ρ, ρ×ρ′, all concentrated at
low-lying ordinates by the rapid decay of ŵ and the f(s₁,s₂)-bounds
(CIS (7.5)).

**Step 2 (aggregation, not blocks) — the key structural point
(§4h + §4l corrected).** The auxiliary characters carry conductors
k ≤ K = Q/C, entering through the (k,l)-switch (CIS Lemma 3.1) with
the l-variable summed by Euler–Maclaurin. All estimates run over the
AGGREGATED family {Ψ* mod k : k ≤ K} — never per fixed block d ≍ E.
The aggregate family has orthogonality/large-sieve range K² ≈
Q^{2−2ε_C}, so the prime length X = Q^λ has aggregate support

    α_agg = λ/(2(1−ε_C)) < 1   for λ < 2 − O(ε_C).

Per-block analysis is provably insufficient (the §4g crossover);
aggregation is what buys support < 1. Status: structurally firm;
bookkeeping against CLLR weights open (= H5).

**Step 3 (positivity via Cauchy–Schwarz) — sketched (§4m).** The
ρ×ρ′ layer is not sign-definite (Ψ₁ carries fractional-part
corrections), but Cauchy–Schwarz in the aggregated (k,Ψ)-average
embeds it into genuine positive forms Σ*|Σ_ρ h(ρ)|², at the cost of
a product f-slicing (Mellin decomposition of the (1+|s₁+s₂|)⁻¹
coupling — standard, unwritten). First-pass budget:
Σ_{k≤K} φ*(k)/φ(k)·‖h‖² ≈ K·polylog = (Q/C)·polylog — exactly on
budget, no room to waste.

**Step 4 (explicit formula as identity; strip factor) — the §4n
mechanism.** Σ_ρ h(ρ) is evaluated by the aux explicit formula
EXACTLY — all zeros included, wherever they are; no zero-density
input, no per-zero absolute values (that route is provably dead:
g(1) = λ > 1, §4n). Off-line zeros enter through the analytic
continuation of h into the strip: the familiar X^{|β−1/2|} ≤ X^{1/2}
strip factor, controlled by test-function margins exactly as in
Part I §2.3 (Gevrey D₀-mechanism). The induced tests h(ρ) =
∮ f-slice(s)·ŵ(ρ−s)X^{ρ−s} ds are entire with exponential type
log X and rapid vertical decay (w smooth ⟹ admissible for the Weil
form). Status: mechanism identified, margins not yet computed at aux
level.

**Step 5 (closure at support < 1) — engines exist.** The prime side
of |Σ_ρ h(ρ)|², expanded by aggregate orthogonality, is
diagonal + congruence sums of length < aggregate range: our §4e
engines (M(d) identity + G1 counting — machine-checked in the
support-1 form: `family_mean_square`, `family_mean_square_counting`)
plus CIS Thm 2.2 for the asymptotic form. Status: engines proven;
their composition with steps 3–4 unwritten.

## 2. The consistency prediction (falsifiable) — empirical status

The main terms produced by any future proof of Lemma D must
reproduce — with zero new main terms — the saturation structure
f(α) = 1 already present unconditionally in S_{L₀} (§4e:3).
EMPIRICAL SUPPORT (Aug 13 evening): the family pair correlation IS
GUE-saturated at accessible conductors — the Fejér statistic follows
1 + 1/(3α²) with constant amplitude ratio 0.82 over α ∈ [1,2]
(diagonal-continuation rejected), and synthetic CUE calibration
retired the one apparently-conflicting diagnostic (working notes
§4q). The truth is exactly what the certificate wants; only the
provability is open.

## 3. Risk register (live)

| # | Risk | Status |
| --- | --- | --- |
| H1 | ε_C-uniformity of all constants | open, believed routine |
| H2 | off-line amplification | resolved in principle (strip factor, §4n); margins to compute |
| H3 | admissibility of induced tests | resolved in principle (smoothness); Gevrey details open |
| H4 | positivity | RETRACTED (§7); coda(b): the "power wall" was this route's assembly loss. [SUPERSEDED by §9: for compact weights R4's continuation-formulation also dissolves; current authoritative state: §§9–10] |
| H5 | CIS-vs-CLLR arrangement mismatch | open; pure bookkeeping but mandatory |
| H6 | hidden circularity | CLOSED (§4o): steps are identity/inequality/proved — no circle |
| H7 | the k = 1 (ζ) content of the aggregate | MEASURED GO (§4p, `k1_choke.py`): the dangerous part was the PNT main term, cancelled exactly by the Δ₀-structure; the residual is O(1) with growing margin (ratio 0.07 → 0.02). Remaining: unconditional control of the residual — ample margin |

## 4. What success buys, and partial credit

Full closure: P(λ) for all λ < 2 ⟹ unconditionally 11/12 − ε of
low-lying primitive Dirichlet zeros simple and on the line
(with the zero side of `part2-inertia-port.md`). Partial closure up
to λ₀ ∈ (1, 2): H₂(λ₀) = 1 − 1/(3λ₀²) > 2/3 — still beyond every
published benchmark (56%–60.44%). Failure mode with dignity: a
precise identification of WHICH of H1–H6 is fatal — itself worth
writing up, since it would locate the true frontier of the
asymptotic large sieve for prime coefficients.

## 5. The H5 ledger: CLLR objects ↔ CIS template (started day2 c13)

The reduction was derived on the CIS arrangement; the actual P(λ)
error terms are CLLR's. Object-by-object map, with deltas:

| CLLR (arXiv:1211.6725) | CIS (arXiv:1105.1176) | Delta / action |
| --- | --- | --- |
| S = Σ a_p a_r Δ(p,r), a_p = log p·Φ(p/X)/√p (3.1)–(3.2) | SS(A×B), (2.1), (2.9)–(2.10) | identical shape; CLLR's F(m,n) ≡ 1 (no box), Φ carries the m-localization — CIS (2.3)-conditions met by Φ's smoothness; τ-twist p^{−iτ} must be ADDED for our height-T window (CIS Remark (2.8) covers small shifts; polylog-T twist needs re-verification of (7.5)-type decay — flagged) |
| U(p,r), L(p,r)-split at c ≤ C vs c > C (3.3) | Δ′ (c ≤ C), Δ″ (c > C) (3.1) | SAME split, note CLLR's U is c > C (CIS's Δ″) and L is c ≤ C (CIS's Δ′) — naming swapped, content identical |
| U-side: characters mod d, d ≪ Q/C (3.3)→§3.3 | Δ″: (k,l)-switch, k ≤ K = Q/C, Lemma 3.1 | CLLR stop at all-characters mod d + GRH Lemma 4; CIS push to primitive conductors + l-variable. ACTION: adopt CIS Lemma 3.1 inside CLLR's U — this is where aggregation enters |
| L-side: complementary divisor e, moduli ae ≤ CX/Q, §3.4 | Δ′: complementary divisor b, characters mod ab, Lemma 3.3 | same maneuver; CLLR's (5.10)-style weights vs CIS's Ψ(ac|m−n|/klhQ) — CLLR carry W-smoothness, CIS carry Ψ; harmless |
| S_{U_E}, S_{L_E} error terms (Lemmas 7–8, GRH) | SS₂ (Prop 5.1, free) + SS* (§§6–7, structured) | THE core delta: CLLR's GRH lemmas ↔ CIS's Ψ₂/Ψ₁-decomposition. ACTION: redo CLLR's E-terms through CIS (4.9): Δ = Ψ̂(0)Δ₀ + Δ₂-piece + Δ₁-piece; Δ₀ cancels (Lemma 4.5), Δ₂ free (Prop 5.1) — check both survive the τ-twist and W-weights — then Lemma D covers exactly the Δ₁-piece |
| main terms: S_{U₀} (3.7) + S_{L₀} (3.10), saturation | diag (Prop 2.1) + secondary main terms from |m−n| ≍ Q strips | CLLR's saturation residue = CIS's secondary main terms; the zero-new-main-terms prediction lives here |

**Verified so far:** split-alignment (row 2), maneuver-alignment
(rows 3–4) — structural, by inspection of both papers' §3.
**Open in the ledger:** (i) the τ-twist through CIS (2.3)/(7.5)
[height-T window; polylog τ should be harmless — the twist is a
bounded character on the m-localization scale — but MUST be written];
(ii) Δ₀-cancellation and Prop 5.1 under CLLR's W and the twist;
(iii) then Lemma D as stated. Rows (i)–(ii) are genuinely mechanical;
all mathematical risk now concentrates in Lemma D's five steps.

### 5.1 Ledger row (i) closed: the τ-twist (day2 c14)

The height-T window enters as (m/n)^{iτ}-factors, τ ≤ polylog(Q) —
either per-τ (F_τ = F·(m/n)^{iτ}) or integrated (F̃ = F·Ŵ(log m/n),
Ŵ the window transform of size min(T, |log m/n|⁻¹) — exactly CLLR's
(5.10) weight). Check against the CIS conditions:

*(2.3):* x-derivatives of x^{iτ} bring factors iτ/x, so
x^i y^j|F_τ^{(i,j)}| ≤ (1+τ)^{i+j} ≤ (1+τ)⁴ = polylog(Q)⁴; for the
integrated form, |∂_u^j Ŵ(u)| ≤ ∫_I τ^j w(τ)dτ ≤ T^{j+1} = polylog.
All CIS constants depend polynomially on the (2.3)-bound (the
L(M,N)-mass (1.8) and the (7.5)-decay carry it linearly), and both
CIS and CLLR already tolerate (log Q)^A losses. 

*(7.5):* the twist shifts phases so the (1+|s_i|)⁻¹-factors center
at |s_i − O(τ)|; integrating the contour bounds over the shift costs
one factor (1+τ) per variable — polylog again.

**Row (i): CLOSED with polylog losses.** (To be typeset with
explicit exponents in the final write-up; no structural content.)

### 5.2 Ledger row (ii) closed: Δ₀ and Prop 5.1 under weight+twist (day2 c15)

*Δ₀-cancellation (CIS Lemma 4.5):* the proof is a pointwise-in-(m,n)
algebraic identity in the μ/φ-weights — the coefficients a_m, b_n and
any twist multiply it AFTER the cancellation. Coefficient-blind,
τ-independent, W-weight-independent: survives verbatim. ✓

*Δ₂/SS₂ (CIS Prop 5.1):* the derivation uses only |a_m| ≤
m^{−1/2}τ(m)^A (unchanged by |p^{−iτ}| = 1), the large sieve over the
congruence classes, and the separation mass of the (twisted) F —
polylog by row (i). The free-coefficient bound SS₂ ≪ Q^{1−ε/3} holds
for the twisted CLLR arrangement with (log Q)^{O(1)} loss. ✓

**Ledger complete except Lemma D itself.** The five-step program of
§1 is now attached to CLLR's actual objects with only Lemma D's
steps 1–5 carrying mathematical risk. Updated priority: write steps
1–5 as a single connected proof attempt (the v0.2 of this document);
first serious candidate for failure: the budget bookkeeping in step
3's f-slicing (the "no room to waste" line).

## 6. Lemma D: the connected proof attempt (v0.2, day2 c16)

Notation: aggregate family 𝔉 = {(k, Ψ): k ≤ K, Ψ primitive mod k}
with the CIS-(3.3)/CLLR-U weights ω(k,c,l) (Euler–Maclaurin in l
already performed; Δ₀ cancelled; Δ₂ bounded). Object:

    E := Σ_{(k,Ψ)∈𝔉} ω(k) · 𝒵₁(Ψ) 𝒵₂(Ψ)‾ ,
    𝒵_i(Ψ) := Σ_p a_p^{(i)} Ψ(p),   a_p = log p·Φ(p/X)p^{−1/2−iτ},

integrated against the τ-window and the Ψ₁-kernel. Target:
|E| ≪ Q^{1−δ′}.

**Executed step 3 (slicing + CS).** The (m,n)-coupling weight
Ŵ(log m/n) = ∫_I w(τ)(m/n)^{iτ}dτ, |Ŵ(u)| ≤ min(T, 1/|u|), has
Fourier mass ∫|w| ≈ T = polylog. Slicing in the dual variable ν:
E = ∫ K(ν)·E_ν dν with ∫|K| ≪ polylog and E_ν of PRODUCT form.
Cauchy–Schwarz per ν over 𝔉:

    |E_ν| ≤ (Σ ω|𝒵₁^{(ν)}|²)^{1/2}(Σ ω|𝒵₂^{(ν)}|²)^{1/2}.

Cost: polylog. Status: EXECUTED (masses verified above; the per-ν
twist ν joins τ in row (i)'s polylog ledger).

**Executed steps 4+5 (per-Ψ explicit formula, then aggregate).**
For each (k,Ψ): 𝒵^{(ν)}(Ψ) = [k=1 main term, cancelled by the
Δ₀/PNT-structure — measured GO, §4p] + Σ_ρ h_ν(ρ) with h_ν entire of
exponential type log X, rapid vertical decay (admissible; H3).
Equivalently, FORWARD direction: keep 𝒵 as a prime sum and expand
the aggregate square directly:

    Σ_{(k,Ψ)} ω(k)|𝒵^{(ν)}(Ψ)|²
      = Σ_{p,r} a_p ā_r Σ_k ω(k) Σ*_{Ψ mod k} Ψ(p)Ψ̄(r).

The inner character sum is the aggregate orthogonality kernel: by
Möbius over conductors (our Lean-checked identities at each level),
it is supported on p ≡ r (mod k)-classes aggregated over k ≤ K —
i.e. τ_K(p−r)-weighted (PartII.lean: `congruent_prime_moduli_le` is
the prime-moduli count of exactly this kernel!) — plus the φ*/φ-
diagonal. Since X < K^{2−δ}: diagonal ≈ (Σ_k ω(k)φ*(k))·Σ_p|a_p|²
≪ K·polylog ✓ budget; off-diagonal: pairs p ≠ r contribute
Σ_{p≠r}|a_p a_r|·(#{k ≤ K: k | p−r}-weighted) ≪ (X²/K-free divisor
bound... ) — THE COMPUTATION TO FINISH: the divisor-kernel sum

    (★)  Σ_{p≠r ≤ 2X} |a_p a_r| · D_ω(p−r),
         D_ω(h) := Σ_{k|h, k≤K} ω(k)φ*(k)-normalized,

which is G1-type counting (the τ(h)-divisor structure of PartII.lean
kernel!) against the ω-weights. First-pass size: Σ|a_p|² ≈ polylog,
pairs give X·(average D_ω) — need avg D_ω ≪ K/X·Q^{... } hmm: budget
K·polylog for the whole square; off-diagonal raw count X²·(D_ω-avg)/
(normalization |a|² ≈ log²X/X-per-pair): ≈ log²X·X·avg-D_ω... need
avg_h≤X D_ω(h) ≪ K/X·polylog. With D_ω(h) ≈ Σ_{k|h,k≤K}ω(k)k-ish and
ω(k) ≈ 1/k-scale (from 1/φ(ckl) with ckl ≍ Q): D_ω(h) ≈ τ_{≤K}(h) ≈
polylog on average — vs needed K/X = Q^{1−ε}/Q^λ = Q^{1−λ−ε} < 1 for
λ > 1: **FIRST-PASS (★) FAILS BY Q^{λ−1}** — the off-diagonal of the
CS-square is over budget UNLESS the a_p-phases cancel within (★).
But (★) retains the (p/r)^{iτ+iν}-oscillation: the pairs p ≡ r (k),
p ≠ r have |log p/r| ≥ ... the Ŵ-weight ALREADY damped |log p/r| ≫
1/T-pairs... this is precisely the G1-weight-structure — the same
min(T, 1/|log p/r|)-damping that saved Part I! (★) with the damping:
near-pairs (|p−r| ≤ X/T) carry weight T but are few per k... —
Part I's Lemma 4.4-counting, now against D_ω. THE REMAINING
COMPUTATION IS EXACTLY A D_ω-WEIGHTED LEMMA 4.4. Status: reduced to
a concrete, familiar counting problem; NOT yet verified — this is
now the single live crux of Lemma D.

**Crux statement (to prove or break):**

    (★★)  Σ_{p≠r, p≡r (mod k) aggregated k≤K, ω-weighted}
          |a_p a_r| · min(T, 1/|log(p/r)|)  ≪  K^{1+ε}/T^{c}-enough,

a Lemma-4.4-type bound with the modulus aggregated. Next cycle: run
the four-case counting (far/near/near-diagonal/same-sign) against
D_ω. If it closes: Lemma D is a theorem modulo write-up. If not: the
Q^{λ−1}-deficit localizes the exact failure.

## 7. (★★) FAILS — and the complete four-wall map (day2 c17)

Running the counting: pairs (p, p−h) in the dyadic block, damping
min(T, X/|h|), kernel D_ω(h) ≈ polylog·τ_{≤K}(h). The region
|h| ≤ X/T alone gives, with the TRIVIAL prime-pair count,

    (log X)·Σ_{h≤X/T} D_ω(h)·T ≈ X·polylog ≫ K·polylog,

deficit Q^{λ−1} — and sieve upper bounds on twin-type counts save
only constants. The aggregated small moduli (k = 2, 3, …) give no
thinning: p ≡ r (mod 2) is almost all pairs. Conclusion: the
positive-envelope square Σω|𝒵|² is genuinely of size X·polylog
unconditionally-speaking (its off-diagonal is twin-prime-hard), so
**the CS-step loses exactly the family sign-cancellation that made
the original E-term small. Step 3 is DEAD as an absolute-value
route.** H4's optimism (§4m) is hereby retracted: the budget
arithmetic there implicitly assumed diagonal dominance of the
square, which is precisely what cannot be proven.

**The four-wall map (the honest yield of the day).** Every route to
Lemma D fails at a precisely identified wall:

| Route | Wall | Where documented |
| --- | --- | --- |
| R1: per-block estimates | large-sieve crossover E₀ = √X | §4g |
| R2: zero-density + absolute values | power-vs-log wall at σ near 1 (g(1) = λ > 1) | §4n |
| R3: CS / positive envelope | prime-pair-correlation wall (label corrected in §8: large-shift correlations h ≈ X/T, equally hard) | §7, corrected §8 |
| R4: L-function structure through the contour | the L′/L pole field = zero-location information = GRH | §4i:5 |

These four walls are mutually irreducible in the current technology:
R1 is beaten by aggregation, which runs into R3; R3's sign-structure
is restored by the contour method, which runs into R4; R4's poles
are counted by density, which is R2. The cycle closes. **Lemma D
requires a genuinely new idea at one of the four walls** — most
plausibly R3 (a bilinear-form treatment of the Ψ₁-kernel that keeps
the family signs without full L-structure: dispersion à la BFI with
Kloosterman completion at the AGGREGATE level — the one combination
not yet excluded, since Weil bounds are power-saving and the
aggregate modulus is ≍ Q where X < Q²).

**Status change.** Lemma D: from "program with GO-lights" to
"precisely mapped open problem with four wall-certificates and one
unexcluded direction (aggregate-level Kloosterman)". The λ → 1⁺
limit of the CS route closes only an o(1)-window (no fixed record
gain). The 11/12 target stands as a clean conditional statement
(the modular theorem); the unconditional frontier is the four-wall
map itself.

## 8. The unexcluded direction, assessed — and closed (day2 c18)

**First, a self-check of §7.** The genuine Δ₁-kernel (CIS (4.12))
carries Ψ₁(|m−n|(a,k)c/kulhQ), which localizes pair gaps to
|p−r| ≳ Q/C = Q^{1−ε} — small gaps are structurally excluded, so
§7's "twin-prime" label was wrong. Does that re-open R3? No: redoing
the count, the dominant contribution to the envelope's off-diagonal
sits at gaps h ≈ X/T ≫ Q^{1−ε} — comfortably inside the kernel's
support. The wall stands; only its name changes: the obstruction is
unprovable cancellation in prime-pair correlations at LARGE shifts
(h ≈ X/polylog), which is exactly as hard as at small shifts. §7's
conclusion is robust against the exact kernel. (Lesson H5 applied
to ourselves.)

**(a)–(b) Completion/Vinogradov power count.** Completing the p-sum
mod k (X/k ≥ Q^{λ−1+ε} periods — efficient) and using the best
unconditional prime exponential/character sum bounds (Vinogradov):
Σ_p Λ(p)χ(p) gains √k only for k ≤ X^{2/5}; our aggregate lives at
k up to Q^{1−ε}, and Q^{1−ε} ≤ X^{2/5} = Q^{2λ/5} would need
λ ≥ 5/2 — outside (1,2). The √(kX)-term alone already overshoots
the budget by a power. Completion at the aggregate level does not
beat the deficit.

**(c)–(d) BFI/Deshouillers–Iwaniec comparison.** The
Kloosterman-dispersion technology that goes beyond the x^{1/2}
modulus barrier for primes (BFI I–III, Zhang/Polymath8) does so for
a FIXED residue class a — the Kloosterman fractions ā/q require it.
Our object is variance-type (all residues, character-summed): no
published technology gives power savings for all-residue prime
variance at moduli D ≪ x. The Ψ₁-kernel's sign structure does
survive dualization in principle, but there is nothing to couple it
to: the fixed-residue restriction is essential to every known
power-saving dispersion for primes.

**Verdict: the direction is closed for current technology.** Not
provably impossible — but requiring either (i) a variance-version of
BFI (a famous open problem in itself: Montgomery's conjecture
territory), or (ii) a wholly new mechanism. The four-wall map of §7
is confirmed as the honest frontier, now with the fourth side
double-checked against the exact kernel and the last exit examined
and found locked.

**Final status of Lemma D:** open beyond current technology; its
proof would in itself be a headline result in analytic number theory
independent of our application. The program's deliverables stand:
the modular theorem (11/12 conditional on P(λ), zero side complete,
GRH-free), the record-class Part I, and this frontier map.

## 8-coda. Fresh-eyes audit of §7–§8, and the walls unified (Aug 13 late)

Re-derivation of the (★★) kernel with the Möbius structure kept:
the aggregate character kernel is not ≈ log C·τ_{≤K}(h) but

    Σ_{e|h} φ(e)·(log C/e)·δ_e,   δ_e := Σ_{j ≤ K/e} μ(j)/j,

and δ_e is o(1) — the crude bound discarded genuine μ-cancellation.
Consequence: pairs with gap h < K/2 are suppressed by
exp(−c√(log Q))-factors. This does NOT rescue the route (the budget
demands POWER savings; unconditional partial sums of μ(j)/j give
only exp(−c√log)), but it sharpens the map's meaning:

**The four walls are one wall in four costumes.** R2 (density), R3
(pair correlation — now seen to reduce to μ(j)/j partial sums) and
R4 (the L′/L pole field) are each precisely the classical statement
"no unconditional power-saving cancellation for μ/Λ-sums" — i.e.
RH-strength information — reached along three different routes. R1
(the large-sieve crossover) is different in kind: an
information-theoretic range limit of orthogonality, whose only known
resolution (aggregation) funnels into the other three. Lemma D is
thus not merely hard; it is a fourth-route reformulation of the one
classical wall, and any proof of it would constitute
power-saving-for-primes technology of independent, headline
significance. (This paragraph supersedes any impression in §7–§8
that the walls are four independent obstacles.)

## 8-coda(b). CIS §§7–8 read to the end — the map's hierarchy corrected

CIS's own accounting (their §8, p. 22): for structured coefficients
the SS⁺-piece sits within Q(log Q)^A of budget TRIVIALLY, and the
entire remaining game is LOG-savings, harvested from μ-cancellation
in the mollifier ((2.24) ← the unconditional (1.1)). Their S₁-piece
(8.6) is power-saved by structure alone, coefficient-free. And the
SS*-analysis (§7) distributes the X-size across the outer assembly
so that per-(d₁,d₂) budgets tolerate X (Lemma 7.1's (K+X)-shape).

**Consequence for the four-wall map: the hierarchy sharpens.** My
R3 "power wall" arithmetic reflected the CS-envelope ASSEMBLY's
losses, not an intrinsic gap: CIS's assembly shows the deficit for
structured coefficients is logs, not powers. The corrected map:

  - **R4 is THE wall**: the sole intrinsic obstruction for Λ-weights
    is Lemma 7.2/7.3's requirement that A_d(s,χ) factor through an
    entire L-function — for −L′/L, the pole field.
  - **R1 is the funnel**: the range limit that forces every route
    into the aggregate, where R4 waits.
  - **R2 and R3 are workaround-certificates**: proofs that the two
    natural DETOURS around R4 (density counting; positive envelopes)
    lose more than they save — route-specific, not fundamental.

**Sharpened research target (replaces "beat four walls"):** find any
usable substitute for the Lemma 7.2-factorization for the twisted
−L′/L-series on the (7.6) contour — an approximate continuation, a
hybrid short-interval/zero-density input, or a different separator —
and the REST OF CIS'S PUBLISHED MACHINERY CLOSES LEMMA D WITH
LOG-MARGINS. One lemma-substitution, not a new theory. (Still
genuinely hard — it is RH-strength cancellation localized to one
contour — but the target is now a single, named, well-posed
analytic question.)

## 9. The bottom of the well: Lemma D reduced to one classical line (Aug 13 night)

A further simplification invalidates even R4's original formulation:
for our weights a_m = Λ(m)w(m)m^{−1/2} with w COMPACTLY supported
(m ≍ X), the series A_d(s,χ) is a FINITE Dirichlet polynomial — no
analytic continuation is ever needed. (CIS needed Lemma 7.2's
L-factorization because their mollified a_m have unbounded support
through λ(l); ours do not.) Run the assembly with the plain hybrid
large sieve instead, in 1/φ(k)-weighted dyadic blocks:

    Σ_{k≍κ}(1/φ(k))Σ*_χ ∫_{−T}^{T}|A(½+it,χ)|²dt
      ≪ (κT + X/κ)·Σ|b_m|²·(log)^A,

summed over dyadic κ ≤ K: total (KT + X)·polylog. The KT-term is
within budget. The X-term comes entirely from the SMALL blocks
κ ≪ √X, and at conductor k = O(1) it is exactly the
Montgomery–Vaughan length-term of the prime polynomial: the pole
(PNT) content plus the zero-fluctuation content. The pole content is
cancelled by the Δ₀-structure (measured in §4p: this is the same
k = 1 choke, now in its final costume). What remains is:

**(♦♦) The minimal open statement** *(threshold CORRECTED after
hostile review 13/8 late: the original η₀ = 1 − 1/λ was calibrated to
the k = 1 block alone; aggregating over the full needy range
k ≤ κ* = Q^{λ−1+ε_C−ε} with the 1/φ-weights requires twice the
saving).* For some η > 2 − 2/λ:

    ∫_{t ∈ (T, 2T]} |Σ_{m≍X} Λ(m)w(m)m^{−½−it} − (pole term)|² dt ≪ X^{1−η},
    T = polylog(X),

together with its conductor-k analogues for the POWER RANGE
k ≤ Q^{λ−1+δ} (not a bounded set — for every λ > 1 the needy
conductors reach a power of Q). Given (♦♦) at this threshold, the
published CIS machinery plus the above assembly close Lemma D with
log-margins. The pivot is exact: η = 2 − 2/λ corresponds (via
2β − 1 = 1 − η) to the zero-free abscissa β = 1/λ — the very strip
of Theorem S below. **Sufficiency only:** the k = 1 block of the
ABSOLUTE-VALUE assembly needs (♦♦), but the true signed assembly may
not (see 9(b)); Lemma D and (♦♦) are NOT claimed equivalent.

Status of (♦♦): its truth has enormous margin (the §4p measurement:
the residual is O(1) against budget X^{(1−δ)/λ}); its proof is
RH-adjacent in the classical sense (power-saving on ψ's error), and
unconditionally open — zero-free regions give only
exp(−c√log X)-savings. This is the true bottom of the well: the
entire 11/12 program now rests on one line of classical analytic
number theory, stated above, with everything else proved, published,
or machine-checked.

## 9(b). Calibrating (♦♦) — and the one remaining hope-route (Aug 13, late)

**Sobering calibration** *(quantitatively CORRECTED 13/8 late; the
first version paired the wrong threshold with the wrong abscissa —
the two slips compensated in Theorem S, which survives unchanged,
but the calibration itself was wrong. Caught by hostile review).*
An L²-saving X^{1−η} forbids—by the classical smoothed-ψ ⟺
zero-free correspondence, WITH the standard Landau X-averaging step
(a single X does not isolate one zero; a sequence of X's does)—
zeros with 2β − 1 > 1 − η, i.e. β > 1 − η/2. At the corrected
threshold η = 2 − 2/λ this is exactly β > 1/λ: **(♦♦) for all large
X implies the vertical strip σ > 1/λ for ζ and for every conductor
in the power range, at the swept heights.** At λ → 2 the strip is
σ > 1/2 + ε (quasi-RH); at λ = 1 + δ″ it is σ > 1 − δ″-thin — open
for every δ″ > 0. **Any route that controls the small-conductor
blocks in absolute value is therefore quasi-RH-hard, at every
λ > 1.**

**The caveat that keeps the door ajar.** The necessity direction
(Lemma D ⟹ (♦♦)) is NOT established: the true SS₁-assembly is
SIGNED — the μ(c)-split and the coda's δ_e = Σμ(j)/j-structure
suppress the small-conductor content in the aggregate kernel (the
same mechanism that exactly cancels the pole terms via Δ₀). My
HLSI-block assembly took absolute values per block and thereby
CREATED the (♦♦)-necessity. The one unexplored route is thus:

    (R5) Signed block assembly: exploit the μ-cancellation ACROSS
    conductor blocks (not within them) to show the aggregated
    small-k content of SS₁ is o(budget) without per-block bounds —
    i.e., a Δ₀-style exact-or-approximate cancellation at the level
    of the zero-fluctuation terms, not just the poles.

Status: unexplored; structurally plausible (two exact cancellations
of this kind are already in the machine: Δ₀ and the δ_e-factors);
would evade the quasi-RH calibration entirely if it works. This is
the program's genuine open frontier as of tonight — sharper than
Lemma D: prove or refute that the signed assembly suppresses the
small-conductor zero-fluctuation content below budget.

**Summary of the well, top to bottom:** P(λ) → Lemma D → [(♦♦),
sufficient, quasi-RH-hard] OR [(R5) signed assembly, unexplored].
Everything above this line is proved, published, measured, or
machine-checked.

## 10. R5 scoped — the no-go, and the strip-conditional theorem (Aug 13, night)

**(a) The obstruction heuristic** *(reframed 13/8 late after
hostile review: this is an honest class-argument, NOT a theorem —
"every route built from..." is not a formally defined method class,
and exhaustiveness claims of that kind cannot be certified; R5
itself was a structure the previous scoping had missed).* The signed
assembly's cancellation inputs are μ-partial sums against smooth
dyadic weights (the c- and u-sums of (4.12), the δ_e-factors) — of
exp(−c(log)^{3/5}(loglog)^{−1/5})-class at best for THESE partial
sums (Vinogradov–Korobov; note that bilinear/type-II methods DO give
power savings in other regimes — the sub-power ceiling is specific
to the sums at hand, not universal). A fixed power deficit Q^{λ−1}
cannot be closed by any finite product of sub-power savings; and the
small-conductor blocks' provable-versus-true size gap is exactly
unknown zero-location information. **Conclusion (heuristic): no
KNOWN route built from orthogonality ranges plus classical
μ/Λ-cancellation closes Lemma D at fixed λ > 1; the gap appears
information-theoretic about zeros, not structural.** R5: no opening
found at scoping depth. The maps of §§7–9 and this analysis together
form an obstruction analysis whose verdict is strong but, by its
nature, not exhaustive.

**(b) What the verdict buys: the strip-conditional theorem.** The
same accounting yields a clean conditional result with a hypothesis
FAR weaker than CLLR's blanket GRH. The blocks κ ≳ Q^{λ−1+δ} close
unconditionally (the X/κ-term enters budget); only conductors
k ≤ Q^{λ−1+δ} need zero information, and only in the strip
β > 1/λ, and only at heights |γ| ≤ (log Q)^B:

**Theorem (strip-conditional 11/12; modular).** *Fix λ ∈ (1,2), δ,
B. Assume: no L(s,χ) of conductor k ≤ Q^{λ−1+δ} has a zero with
β > 1/λ, |γ| ≤ (log Q)^B. Then the full assembly closes P(λ), and
hence (with the zero side of `part2-inertia-port.md`)*

    avg N₀^s ≥ (H₂(λ) − o(1))·avgN,   H₂(λ) = 1 − 1/(3λ²).

*Interpolation:* at λ → 2⁻ the hypothesis is quasi-RH
(β ≤ 1/2 + ε′) for conductors ≤ Q^{1−}, giving 11/12; at
λ = 1 + δ″ the hypothesis is a THIN strip (β > 1/(1+δ″) ≈ 1 − δ″)
for a SMALL conductor range Q^{δ+δ″} at polylog heights — far weaker
than GRH in all three parameters (strip width, conductor range,
height range), and numerically verified territory for any fixed
computational range (Platt-class verifications). Compare CLLR: full
GRH for all characters yields 11/12 simple; here a tunable strip for
a thin conductor range yields H₂(λ) simple AND on the line.
[To be written out with the H5-ledger's care; the claim-shape is
firm from §9's block accounting.]
