# Directed proof review of the deposited 2.5, for a corrective 2.5.1

16 November 2026, night. A hostile Fable referee read the deposited
text (build 73dc454) against the four proof checks and the six local
points of external-review/arxiv-andringsforslag-v25.pdf, with the
10 August source preprint open. Numerics by mpmath at 25–40 digits
unless stated. This file is its report, condensed; line numbers are
those of the deposited `latex/family-theorem.tex`.

**Nothing found is fatal for Theorem 1.1.**

## Check 1: the end-effect transfer (Proposition 7.1, Appendix B.6)

The upper bounds hold. Defects:

- The definitions of K_d, K_∞, E_1, E_2 sit in B.6 (2629–2637), not in
  the proposition. Adequate.
- E_1 (2724–2728) is complete; the constants 10Ψ_0² + (3/π)C_2Ψ_0L
  check out.
- E_2 (2738–2739) is asserted, not derived: no display integrates the
  logarithmic growth of B̄ against ψ. Reconstructed from the source's
  Lemma 5.4 with B̄(τ) ≤ B̄ + log(Δ/T); the claimed size is true.
- B̄_I is a supremum over |τ| ≤ 2T (2720), but the region Δ ≤ 2T
  reaches |τ| = 4T. With the supremum over |τ| ≤ 4T, Lemma F(iv) gives
  ≤ 0.4775 l + 1.41, so ≤ l/2 for l ≥ 63 (the text has l ≥ 60).
- 2746: "size ≪ C_2 l/T" is per lattice point; the summed piece is
  ≪ C_2 L l.
- 1699–1701 and 2713 credit the absorption of the growth to the Gevrey
  envelope; 2747–2748 credits the r⁻² branch, which is correct.
- **The ≍ is not proved anywhere** (1612, 1711, 1806–1808, 2766, 3793),
  and the two-sided "lattice tail is of size ≍ L³l²Ψ_0" (2731–2735) is
  unproved. In the model ν ≡ 1 with the actual window (L = 16…128,
  T = 30, 60) the ratio |E_1|/(L³Ψ_0) falls like 1/L, so the two-sided
  claim is false in that model. Correct statement:
  (|E_1| + |E_2|)/(L²M̄) ≪ (2+ε_0)(log log q)²(log q)^{−(2+ε_0)}.

## Check 2: from fixed bandwidth to λ(q) (Section 5, Proposition 5.1)

No gap in substance: no step silently uses fixed λ; the constants
depend only on ϱ_B (through C_ϱ, C_2), ε_0 and λ ≥ 1/2. Statement
defects:

- Proposition 5.1 is stated at the single point λ(q), so "independent
  of λ" is vacuous; it should be stated for λ ∈ [1/2, 1) with X < q/2.
- 1494, 1608: "θ_0 ≤ (log q)^{−K} for every fixed K" under q ≥ q_0(ε_0)
  is false as printed; correct is θ_0 ≪_{K,ε_0} (log q)^{−K}. Its use
  needs one fixed K > (3+ε_0)/2 and is correct.
- The list (a)–(h) omits the (R3) error (O(l² log L), O(ℓ⁻²)) and the
  (R4) error O(L² log L); both are λ-free and relatively ≪ 1/l².

## Check 3: the Montgomery–Taylor variant (Appendix D)

The transfers are justified as printed (κ_ramp = 1.041535,
Ξ_1 = 0.0068994, κ_MT = 1.048722, 15.5/L and 7.7/L rechecked). Not
proved in print: 1/a ≤ 2 for Lemma 3.4 with the product window (D.7
gives numerics); one line suffices, a ≥ (1 − 2/L) cos(1/√2) ≥ 0.5068
for L ≥ 6, λ ≤ 1. False as printed, wording only:

- 3476–3477, 3511–3513: "no change of constant", "Ψ_0 … unchanged",
  against 3243–3248 (C_2 moves from 31.3 to 32.6);
- 3359–3363: "that one substitution and no other";
- 3583: "A8's left-hand side is window-free" (it carries a = 1 − 2/L,
  which fails for φ_MT);
- 1551–1552: Proposition 5.1(h) "unchanged";
- 3564–3566: "Nothing consumes its value" (m* consumes b = ∫v²).

No numerical consequence: C_2 and Ψ_0 enter no admissibility condition;
Table 2 reproduced (A7 roots 10^{361.32}, 10^{169.45}, 10^{77.14}; the
variant 362.17, 169.88, 77.35); A8 roots with the variant's a and H*
are 10^{7.83}, 10^{5.31}, 10^{4.39}. No threshold moves.

## Check 4: sharp side claims

- Proposition 7.3(b), the supremum 0.02981: computed, not proved.
  Recomputed 0.0298048 at τ = 1, κ = 0 (grid on [1, 400] plus
  asymptotics; not interval arithmetic). Theorem 1.1 needs only a
  q-free O(τ⁻²). B.3 Step 6 (2559–2564) needs a constant ≤ 0.97 at
  τ = 1 and should cite the available one.
- Appendix D: the rate constants agree (0.7045698 at λ = 1, 0.8479355
  at λ = 0.9, flat profile 0.6429136; direct finite-L evaluation
  converges to them). The optimality of cos(√2 λs) for the limit
  functional is proved in sketch and was re-verified. "0.704570 is not
  improvable by any profile change" (3464–3467) is not proved in
  print and is false if the profile may vary on scale 1/L.
- Neither claim is used in Theorem 1.1 or its variant.

## The six local points

All six CONFIRMED (R1 at 232; R2 at 1341–1343; R3 at 1715–1716; R4 at
the sites above; R5 at 3749–3750; R6 at 3476–3477 and 3511–3513).
I_b = 7.02985840661…·10⁻³ (the printed 7.0299 is rounded up; no bound
fails). C_ϱ = 25609.94 ≤ 2.6·10⁴; ‖ϱ_B′‖_∞ = 2.605407; C_ϱ² =
6.55869·10⁸, so the printed "= 6.56·10⁸" (1054, 3354–3355, 3691) and
"= 7.24·10⁸" (3569–3570) should read "≤".

## Also false as printed

- 909: "(1+wr)² is (1+w)²r²(1+O(1/D_0))"; it is
  w²r²(1+O(1/(wD_0))). The conclusion holds because
  (1+wr)/r ≤ 1+w for r ≥ 1.

## Not verified by this review

The Alpöge–Furman PDFs and the label correspondences (only the
10 August preprint was consulted: Lemma 5.4, Theorem 5.8, §7.1); the
source's Propositions 5.5–5.7 beyond reading; Lean, repository
scripts, Part II, Appendix C; Lemmas 3.1, 3.2 and 3.4 were read, not
audited line by line; the E-size test is the ν ≡ 1 model, not the
averaged kernel.
