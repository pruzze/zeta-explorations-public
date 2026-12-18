# The tail lemma, envelope-generic — rewrite v2 (post-refereeing)

**Status: CANDIDATE, revision 2.** v1 was hostilely refereed 23 Aug
(VERDICT-TAIL.md): §3's far block was REFUTED (one factor of e^{−Φ} where
the suppression needs two) and six further defects were listed. This
revision applies the full 7-item edit list; the referee's own fix — the
abstraction (A6″) of the tex's √(wT) ≥ 2√(wD₀) — is adopted. Delta
re-verification COMPLETE (23 Aug): §2 CONFIRMED, §3 conditionally
CONFIRMED, and this v2.1 applies the delta round's five remaining edits
(A6″ factor 2.4, ψ-ratio crossing at 80, A3 resolution against tex:220,
§5 cleanup, [AUDIT-pending] marking). Nothing touches latex/.

Numeric constants: computed (`envelope_constants.py`), never recalled.
The formerly [V2-pending] numerals are now IN-REPO VERIFIED
(`v2_pending_check.py`, 23 Aug): the honest Ingham slope c_I = 0.3897
holds with margin 2.6–6.1 on x = 10²..10⁸, and the A7-analogue roots at
the v2.1 constants are, like-for-like against the article's A7 form
(10^169.45 / 10^77.14 at ε₀ = 1/2): Ingham 10^74.2 / 10^32.0, K-box
10^62.8 / 10^25.2. All external dependencies closed 23 Aug (see checklist).

---

## 0. Setting (unchanged from the article, with the two silent hypotheses restated)

Window φ: even, 0 ≤ φ ≤ 1, supp φ ⊆ [−L/2, L/2], flat plateau, ramps of
total width ≤ 2w per edge. The article defines a := L^{−1}∫φ² (tex:220)
and A3's operative requirement is a ≥ 1/2 (tex:377); for ITS window the
ramp shape gives a ≥ 1 − 2w/L, whence A3 reads L ≥ 4. The windows of
§§4–5 have plateau length L − 4w (mollifier of full width 2w per side),
so a ≥ 1 − 4w/L and **A3 strengthens to L ≥ 8w** — same functional
requirement, window-specific arithmetic; no conflict with the tex. Gabor lattice
τ_k ∈ I, spacing h = 2π/L. Off-window zeros ρ = β + iγ, y := β − 1/2,
D := dist(γ, I) ≥ D₀ ≥ 1. Conductor-uniform density
N_χ(t+1) − N_χ(t) ≤ A₀ log(q(t+3)).

## 1. Envelope hypotheses

An **admissible envelope** for φ is a pair (C_E, F), C_E ≥ 1,
F : [1, ∞) → (0, ∞), together with a nondecreasing **suppression exponent**
Φ : [1, ∞) → [0, ∞), such that:

- **(E1)** |φ̂(x − iy)|² ≤ e^{L|y|} C_E² F(|x|) for |x| ≥ 1, |y| ≤ 1/2.
- **(E2)** F is nonincreasing on [1, ∞), and F(D) ≤ C_dbl F(D+1) for
  all D ≥ D₀.
- **(E3)** With G(D) := ∫_D^∞ F(u) du:
  C₄ := Σ_{j≥1} log(5j) G(j)^{1/2} < ∞, C₅ := Σ_{j≥1} G(j)^{1/2} < ∞.
  *(C₄, C₅ may depend on the envelope's parameters — for the K-box they
  grow like √K·log K; the corollary's constant carries them explicitly.)*
- **(E4)** G(D) + ∫_D^∞ G(u) du ≤ C_col e^{−2Φ(D)} for D ≥ D_col.

## 2. Lemma (tail, envelope-generic)

*Assume (E1)–(E3), A3, A6 (D₀ ≤ T), and D₀ ≥ 1. Then*

    ‖Ê_χ‖₁ ≪ A₀ C_dbl C_E² X^{1/2} L [ log(qT)·(G(D₀) + ∫_{D₀}^∞ G)
                                        + G(T)^{1/2}(C₅ log(qT) + C₄) ] ,

*the ≪ absolute. (The chain below in fact produces 2/L in place of the
displayed L; the lossier L is kept deliberately, matching the article's
own convention at the same step.)*

### Proof

**Step 1 (rank-one reduction).** Verbatim from the article:
‖E_χ‖₁ ≤ Σ_{γ∉I′} m_ρ‖u_ρ‖₂², and ‖Ê_χ‖₁ ≤ (2/L²)‖E_χ‖₁, the factor 2
using a ≥ 1/2, i.e. A3.

**Step 2 (strip).** By (E1) and |y| ≤ 1/2:
|φ̂((γ−τ_k) − iy)|² ≤ X^{1/2} C_E² F(|γ−τ_k|).

**Step 3 (lattice sum, one-sided).** γ lies outside I while every τ_k lies
inside, so the distances |γ − τ_k| form a one-sided sequence
D̃, D̃+h, D̃+2h, … with D̃ ≥ D. By monotonicity (E2) and comparison with
the integral, Σ_k F(|γ−τ_k|) ≤ F(D) + h^{−1}∫_D^∞ F. Doubling absorbs the
isolated term: F(D) ≤ C_dbl F(D+1) ≤ C_dbl ∫_D^{D+1} F ≤ πC_dbl h^{−1}G(D)
(h^{−1} = L/2π ≥ 1/π). Hence Σ_k F ≤ (1 + πC_dbl) h^{−1} G(D), and
‖u_ρ‖₂² ≤ (1 + πC_dbl)(2π)^{−1} C_E² X^{1/2} L G(D).

**Step 4 (shell sum).** Let 𝒟(t) count, **with multiplicity**, zeros at
dist ∈ [t, t+1); 𝒟(t) ≤ 4A₀ log(q(2T+t+3)) (three blocks + the χ ↔ χ̄
reflection, verbatim from the article). So
Σ m_ρ‖u_ρ‖₂² ≪ A₀C_dblC_E² X^{1/2} L Σ_{j≥0} log(q(2T+D₀+j+3)) G(D₀+j).

*Near block (j ≤ ⌊T⌋).* By A6: 2T+D₀+j+3 ≤ 4T+3 ≤ (qT)² (q ≥ 3, T ≥ 1),
so log ≤ 2log(qT); Σ_{j≤⌊T⌋} G(D₀+j) ≤ G(D₀) + ∫_{D₀}^∞ G.

*Far block (j ≥ ⌊T⌋+1 > T; note j ≥ 2).* Here 2T+D₀+j+3 ≤ 3T+j+3 <
4j+3 ≤ 6j (using D₀ ≤ T < j and j ≥ 2), so log(q(2T+D₀+j+3)) ≤
log(6qj) ≤ log(qT) + log(6j) (T ≥ 1). [Round-2 external review, 23 Aug:
the earlier 5j failed on the finite range 5/3 < T < 2 — LHS → 11 vs 10;
verified, repaired to 6j, asymptotics unaffected.] G(D₀+j) ≤ G(j) ≤
G(T)^{1/2}G(j)^{1/2} (monotonicity, j > T). The sums over j > T are
sub-sums of (E3)'s with log(6j) = log(5j) + log(6/5), so the block is
≤ G(T)^{1/2}((C₄ + log(6/5)·C₅) + C₅ log(qT)). ∎

## 3. Corollary (tail size)

*Assume additionally (E4) at D₀ ≥ D_col, the suppression condition*

    **(S)**    2Φ(D₀) ≥ (λl/2)(1 + ε₀/4),

*and* **(A6″)** **Φ(T) ≥ 2Φ(D₀)** *(the envelope abstraction of the
article's √(wT) ≥ 2√(wD₀); NOT implied by A6 — verified per instantiation
below). Then, using X^{1/2} = e^{λl/2}:*

- near block: X^{1/2}(G(D₀)+∫G) ≤ C_col e^{λl/2 − 2Φ(D₀)} ≤ C_col e^{−λε₀l/8};
- far block: G(T)^{1/2} ≤ C_col^{1/2} e^{−Φ(T)} ≤ C_col^{1/2} e^{−2Φ(D₀)}
  (by (E4) at T ≥ D_col and (A6″)), so
  X^{1/2}G(T)^{1/2}(C₅log qT + C₄ + log(6/5)C₅) ≤ C_col^{1/2}(C₄+2C₅) e^{−λε₀l/8} log(qT);

*hence*

    θ₀ ≪ A₀ C_dbl C_E² [C_col + C_col^{1/2}(C₄ + C₅)] · L log(qT) · e^{−λε₀l/8}.

**A7-analogue:** A₀C_dblC_E²[C_col + C_col^{1/2}(C₄+C₅)]·L·log(qT)·e^{−λε₀l/8} ≤ 1.

**Scope note (honesty, replacing v1's overclaim).** §2 generalizes the
article's lem:tail: the Gevrey envelope satisfies (E1)–(E3) with finite
constants (C_dbl ≤ 4e^{2/3}; G(j)^{1/2} ≍ j^{1/4}e^{−(2/3)√(wj)} summable),
and §2 specialized to it reproduces lem:tail's shape. §3 does NOT subsume
cor:tail: with Φ = (2/3)√(wD) the collection (E4) FAILS (G + ∫G carries
polynomial-in-D factors — C_col = ∞), which is exactly why the article's
cor:tail carries its D₀-prefactor. For the Gevrey window the article's
existing corollary stands unchanged; §3 serves the two new instantiations,
for which (E4) holds and the D₀-prefactor genuinely disappears.

## 4. Instantiation A — the Ingham window

μ := ∗_{k≥1}(2a_k)^{−1}1_{[−a_k,a_k]}, a_k := c₀w/(k log²(k+2)), Σa_k = w,
c₀ := 1/Σ_k 1/(k log²(k+2)) (numerically ≈ 0.5297). φ := 1_{[−P,P]}∗μ,
P := L/2 − w. Window properties: even; C^∞; 0 ≤ φ ≤ 1; supp ⊆ [−L/2, L/2];
plateau [−P+w, P−w]; φ nonincreasing in |u| — μ is symmetric and
log-concave (each box is log-concave; log-concavity is preserved under
convolution [Prékopa] and under weak limits [Borell], so the infinite
convolution is log-concave), hence unimodal, and
φ(u) = μ([u−P, u+P]) is then nonincreasing in |u|;
‖φ''‖₁ ≤ 2·TV(μ-density) = 4·(density max) ≤ 4/(2a₁) = **4.56/w**
(the density max is ≤ that of the widest box, convolution not increasing
the sup). *(v1's 3.8/w was unproven; 4.56/w is the provable figure.)*
The source's §7.1 list, itemized: φ ∈ C_c² ✓ (C^∞); even ✓; 0 ≤ φ ≤ 1 ✓;
supp = [−L/2, L/2] ✓; nonincreasing in |u| ✓; ‖φ''‖₁ ≪ 1 ✓ (4.56/w);
‖(φ²)''‖₁ ≤ 2‖φ'‖∞·2 + 2‖φ''‖₁ ≪ 1 ✓ ((φ²)'' = 2(φ')² + 2φφ'';
∫(φ')² ≤ ‖φ'‖∞·∫|φ'| ≤ (1/(2a₁w-scale))·2 = O(1/w)).

**Envelope.** φ̂(ξ) = (2sin(Pξ)/ξ)∏_k sinc(a_kξ). Strip bounds
|2sin(Pz)/z| ≤ 2e^{P|y|}/|x|, |sinc(a_kz)| ≤ e^{a_k|y|}min(1, 1/(a_k|x|));
types sum to P + w = L/2 exactly. Counting certificate (referee-derived,
independent): a_k|x| ≥ e ⟺ k log²(k+2) ≤ M := c₀w|x|/e; k := ⌊M/log²(2+w|x|)⌋
satisfies k ≤ w|x| (c₀/e < log²2), hence log²(k+2) ≤ log²(2+w|x|), hence
k log²(k+2) ≤ M; so #{k : a_k|x| ≥ e} ≥ M/log²(2+w|x|) − 1. Therefore (E1)
holds with **C_E = 1** and

    F(x) := 4x^{−2}e^{−2Φ(x)},  Φ(x) := max(0, c₀wx/(e log²(2+wx)) − 1)

(one accounting only — v1's C_E = 2e double-count removed; the 4 carries
the sin-factor's 2², the −1 in Φ carries the count slack). Φ is
nondecreasing (sup_u 2u/((2+u)log(2+u)) = 0.7467 < 1, computed).

**Auxiliary facts, now proven rather than sampled:**
- *G-bound (one line):* G(D) = ∫_D^∞ 4u^{−2}e^{−2Φ(u)}du ≤
  e^{−2Φ(D)}∫_D^∞4u^{−2}du = 4e^{−2Φ(D)}/D (Φ nondecreasing).
- *(E4) with proof:* for D with Φ(D) ≥ 1 and Φ(2D) ≥ (3/2)Φ(D) (both hold
  for D ≥ 500 at w = 1: Φ(500) = 1.52; and ψ(2D) ≥ (3/2)ψ(D) — the ratio
  2log²(2+D)/log²(2+2D) crosses 3/2 at D ≈ 80, referee-checked — gives
  Φ(2D) = ψ(2D)−1 ≥ (3/2)ψ(D)−1 = (3/2)Φ(D)+1/2; below the turn-on
  D ≈ 115 the claim is trivial, Φ ≡ 0), dyadic blocks give
  ∫_D^∞ G(u)du ≤ Σ_{m≥0} 2^m D·G(2^m D) ≤ 4Σ_m e^{−2Φ(2^m D)}
  ≤ 4e^{−2Φ(D)} Σ_m e^{−2((3/2)^m−1)Φ(D)} ≤ 4e^{−2Φ(D)}·(1 + Σ_{m≥1}e^{−(3/2)^m+1})
  ≤ 9e^{−2Φ(D)}; with the G-bound, C_col ≤ 4/500 + 9 ≤ 10 at D_col = 500.
  *(The script's grid value 1.07 is consistent and sharper; 10 is the
  proven figure.)*
- *Computed (E3):* C₄ = 275.8, C₅ = 51.1, C_dbl = 4.00 (script; referee
  re-estimated C₄ ≈ 283 independently — consistent).
- *(A6″):* Φ(T) ≥ 2Φ(D₀) ⟺ ψ(T) ≥ 2ψ(D₀) − 1 for ψ(D) := (c₀/e)D/log²(2+D).
  Referee-solved on the operative range: the critical factor κ* := T/D₀
  is ≈ 2.33 across D₀ ∈ [6·10³, 4·10⁴] (e.g. D₀ = 1.4·10⁴: κ = 2.2 gives
  1.877 < 1.967 — insufficient), so the safe statement is
  **T ≥ 2.4·D₀** — implied with orders of magnitude to spare by the
  buffer requirement D₀/T → 0 at the corollary's point of use.

**Honest threshold picture** (unchanged from v1): crude-slope D₀(l) is
comparable to or larger than the Gevrey l² at operative l (1.4·10⁴ at
l = 100 vs l² = 10⁴); the l(log l)² shape wins for l ≳ 10³ (honest slope,
now in-repo verified: l ≳ 400). The Ingham window's value at the article's own
T = (log q)^{2+ε₀} is the constant collapse (C_E² = 1 vs C_ϱ² = 6.6·10⁸);
the floor near (log q)^{3/2} at civilized q₀ is K-box territory.

## 5. Instantiation B — the K-box window (UNGATED by PHIPP-AUDIT, 23 Aug)

μ_K := K equal boxes of half-width w/K convolved; φ := 1_{[−P,P]}∗μ_K,
P = L/2 − w; φ̂(ξ) = (2sin(Pξ)/ξ)sinc^K((w/K)ξ). (E1) with C_E = 1:
F(x) := 4x^{−2}min(1, (K/(wx))^{2K}); types P + w = L/2. Suppression
exponent Φ(D) := K log⁺(wD/K). The smoothness audit (PHIPP-AUDIT.md)
found NO consumer requiring ‖φ''‖₁ = O(1) — ≥ 2.5 spare log-powers at
the tightest site — and the audit itself passed hostile verification
23 Aug (AUDIT-SOUND-WITH-GAPS: every headline claim confirmed against
the primary sources; twelve sites re-checked). The verification added
two items to the adoption checklist, both discharged or scheduled:
(i) the main-term functional a, b, J → H(λ) must be recomputed for the
new window — for THIS K-box (flat plateau via 1_{[−P,P]}∗μ_K, ramps of
width 2w) the change is O(w/L), the trivial case the verifier notes,
but the recomputation must be printed at integration; (ii) tex:3453's
residual Gevrey-envelope sentence in B.6 must be edited in the K-box
edition. Remaining obligations otherwise: (E1)–(E4) above plus the
plateau/a ≥ 1/2 check (holds: plateau L − 4w, A3 at L ≥ 8w).

Choose K := ⌈(λl/4)(1+ε₀/4)⌉, D₀ := eK/w ≈ (e/4)λl(1+ε₀/4)/w (LINEAR).
- (S): 2Φ(D₀) = 2K ≥ (λl/2)(1+ε₀/4). ✓
- (E2) on D ≥ D₀ (all Step 3 needs): F(D)/F(D+1) ≤ (1+1/D₀)^{2K+2}
  ≤ e^{(2K+2)/D₀} ≤ e^{2w/e·(1+1/K)} ≤ 3.1 at w = 1, K ≥ 2. *(At the
  transition wD ≈ K the ratio reaches ≈ e^{2w}; (E2) is therefore stated
  on D ≥ D₀, which suffices.)*
- (E3), honest scaling (v1's "≤ 10" deleted — it was false): for
  j ≲ K/w the envelope has not begun to decay and G(j) ≈ 4/j, so
  **C₅ ≈ 4√(K/w) and C₄ ≈ 4√(K/w)·(log(5K/w) − 2)** — they GROW like
  √K ≍ √l. The corollary's constant carries them explicitly; against
  e^{−λε₀l/8} they are polynomially negligible, and the A7-analogue root
  moves only in its lower digits.
- (E4) exact: G(D) = [4/((2K+1)D)]e^{−2Φ(D)} and
  ∫_D^∞G = [4/(2K(2K+1))]e^{−2Φ(D)} for D ≥ K/w, so C_col ≤ 1 — the one
  instantiation where the D₀-prefactor genuinely disappears.
  [KERNEL CONTACT, 24 Aug: the C_col ≤ 1 claim needs **D ≥ 1** as well
  as wD ≥ K — the near term 4/((2K+1)D) blows up as D → 0, so for
  w > K the stated domain alone would make it false. Rescued here by
  §0's global D₀ ≥ 1, and vacuous at the operative w = 1; the Lean
  statement `kbox_col_constant_le_one` carries 1 ≤ D explicitly and
  proves the sharper constant 2/K. Both integral evaluations are now
  machine-verified (`kboxG_eval`, `kboxIntG_eval`), as is the doubling
  bound and (S) at D₀ = eK/w.]
- (A6″): Φ(T) ≥ 2Φ(D₀) = 2K ⟺ K log(wT/K) ≥ 2K ⟺ T ≥ e²K/w = e·D₀
  ≈ 2.7·D₀ — the tail side's whole demand. Combined with the buffer D₀l = o(Tl), the
  tail machinery is content with T/l → ∞; the theorem's floor is then set
  elsewhere (the case-(iv) term: T ≥ (log q)^{3/2+ε}, VERDICT-V1).

## 6. Integration checklist (updated)

- lem:gevrey → (E1)–(E4) + chosen instantiation; lem:tail → §2 (with the
  one-sided Step 3 and the (1+πC_dbl) constant); cor:tail → §3 for the new
  windows, UNCHANGED for Gevrey (scope note above); **A6 must be
  strengthened by (A6″)** — v1's "A6 unchanged in form" was wrong.
- A7 → §3's inequality, constants C_col + C_col^{1/2}(C₄+C₅) included;
  A8's off-diagonal → the R-B1 restatement (VERDICT-V1).
- B.6/G1 re-run; Part II ledger propagation; admissibility table per
  instantiation with the floor-vs-q₀ tradeoff stated.
- Former [V2-pending] numerals: DONE (v2_pending_check.py). Former
  [AUDIT-pending] gate: LIFTED 23 Aug (hostile verification of
  PHIPP-AUDIT: sound-with-gaps; the two gap items folded into this
  checklist — a,b,J/H(λ) recomputation printed at integration;
  tex:3453 edit in the K-box edition). ALL GATES CLOSED: the
  pre-integration package is verified end to end.
