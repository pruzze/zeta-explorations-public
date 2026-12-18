# Verdict V1 — hostile Fable review of the case-(iv) endgame size (night 22–23 Aug)

Reviewer: fresh Fable agent, hermetic brief (BRIEF-V1.md), stance REFUTE.
Full report preserved in the session transcript; operative content:

| claim | verdict |
|---|---|
| C1 (cases (i)–(iii) empty at X < q/2) | **CONFIRMED** — exact arithmetic, no asymptotics, both sign classes re-derived |
| C2 (endgame total ≪ (log q)^{5/2}) | **CONFIRMED at exponent level**; constant C_b = 8πb (up to pair-count convention); referee re-derived every term incl. Chebyshev/partial-summation inputs |
| C3 (floor (log q)^{3/2+ε}) | **CONFIRMED as restatement** — the *printed* display pins T ≥ (log q)^{2+ε} (referee: (log qX)³/(Tl) = 8(log q)^{1/2−ε} at the lower floor, not o(1)); substituting the proof's own three endgame displays is cosmetic, no new mathematics; rate 2πC_b(log q)^{-ε} |
| C4 (no other consumer of the display) | **PLAUSIBLE-BUT-GAP** — A8 + setup thresholds carry the derived 16π and must be re-derived for the new constant (recomputation, not breakage) |

Referee's additions worth keeping:
- **The buffer 4D₀/T strands B1 alone**: at T = (log q)^{3/2+ε} the buffer is
  (log q)^{1/2−ε} ≠ o(1). Lemma-level floor drops; theorem-level floor stays
  at 2 until D₀ is sharpened. (= the night plan's F1/F2 independence,
  independently rediscovered by the referee. V2 addresses F2.)
- 3/2 is sharp against THIS proof: going lower requires beating the CS step
  (e.g. Λ-support of m in Σ r(m)^{-1}) — new mathematics (the Weil avenue).
- A5/emptiness at the lower end: *easier*, threshold
  (3/2+ε)(loglog q)² < log q; uniformity needs q₀(ε, A).
- Diagonal subcase: at most ONE surviving m (q ≡ 1 mod 4), none (q ≡ 3) —
  article's "at most four" generous by 4.
- Lean: `lemma44_total` collects the CRUDE (iv); the sharp
  `same_sign_pairs_sum_le_sharp` exists but is not wired into the total —
  restatement is cosmetic on paper, a real (small) work item in Lean.
- Both 16π and its successor presume ⟨N⟩ = Tl/2π(1+o(1)); quoted material
  gives only ≍ (exponents unaffected).
