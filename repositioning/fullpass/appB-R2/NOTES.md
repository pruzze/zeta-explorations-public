# Style pass — Appendix B (freestanding family second moment / R2 decoupling)

2.4.2 treatment applied to `section.tex` (extracted verbatim into
`orig.tex`, 741 lines; global lines 3070–3811 of
`latex/family-theorem.tex` v2.4.1). Contract:
`.claude/skills/math-prose/SKILL.md` including round-2/round-3
amendments; dispositions: `repositioning/PROSE-INVENTORY.md`
(App B entries: blocklist #4–5; R1, R6, R11, R13, R14, R15, R18,
R19, R20; C55–C66; U7–U11); register calibration:
`repositioning/sample-s4/after.tex`. The 2.4.1 repair of B.6's
interchange bound was treated as hostilely verified prose-borne
mathematics: the corrected growth bound
$|\nu_{X,\chi}| \ll l + \sqrt X + \log(2+|\tau|/T)$ and its
justifying clauses are retained verbatim; only the version
parenthetical around it (C63) was deleted.

## Verification

- `python3 scripts/math_freeze_check.py orig.tex section.tex` —
  **PASS** (Lemma F statement environment and all display blocks
  byte-identical; no display touched anywhere, including all of
  B.6's and B.7's).
- `python3 scripts/prose_lint.py section.tex` — **clean** (exit 0;
  zero blocklist hits, empty repetition report). Baseline had 2
  blocklist hits (`machinery` ×2), both cleared.
- Scope-word check on every rewritten claim: "empty", "non-empty",
  "uniformly", "only because", "for every", "precisely when",
  "exactly" all carried unchanged; the one lexical downgrade
  ("conflated" → "merges") and the one upgrade-avoidance
  ("is fatal" → "is a power of $q$", the inventory's prescribed
  compression) verified equivalent.
- Manual pass over every deleted mathematical assertion completed
  against the ledger below.

## Word count

| | total (`wc -w`) | prose tokens (strip, with M) | prose words (strip, no M) |
|---|---|---|---|
| orig.tex | 5345 | 3875 | 3433 |
| section.tex | 4199 | 2873* | 2502* |
| reduction | −21.4% | −25.9% | −27.1% |

*measured before the final one-line back-reference fix (+1 word).

## Change classes

| class | count | sites |
|---|---|---|
| Version-history / process parentheticals deleted (V) | 12 | Purpose cycle-history ("earlier drafting… possible logical cycle"); C57 ("No lemma of §4/§6 is used" correction log); C59 ("earlier versions quoted 1.5099"); B.5 "Earlier versions described the surviving pair… two-node cycle"; C61 ("Kernel corrected… Region corrected", 2 corrections); C62 ("An earlier version split at $|r|=1$" + inner "quadratically in $\mathcal E_1$"); C63 ("Through version 2.4… caught by an external adversarial review, 23 Aug"); C64/R15 ($l$ vs $\ell$ accounting history); C65 (withdrawn $\ll \ell^2L(qT)^{-K'}$ claim); C66 (scale-mixing $Ll/T$ history); "Retired justification" (repository C.1/C.1$'$ route); B.7 supersession history ("two-line pointer… declared writing task through Version 2.2") |
| Repetitions cut to keeper (R) | 9 stories, 11 sites | R1 (B.5 (G1)-closure recap → one clause + \ref to sec:gaps); R6 (Purpose → two sentences; B.5 acyclicity recap → one cross-ref sentence to §6/§7); R11 (Step 0 keeps the two-line argument; Contrast parenthetical deleted); R13 (B.7 supersession → one clause, no version history); R14 (=C63 deleted; repaired bound kept verbatim); R15 (both B.6 parentheticals deleted); R18 (ingredient list kept once; self-correction deleted); R19 (B.1 and B.6 compressed to "the per-character bound $B$ of (R2)" / "per character $B$ is a power of $q$ (see (R2))"); R20 (Ψ₀ story told once as mathematics, counterfactual narrative deleted, "the minimum is required" warning kept) |
| Uneven-level compressions (U) | 5 | U7 (B.1 "Two points of reading" deleted); U8 (Step 0 contrast deleted); U9 (Step 2 arithmetic narration trimmed, $X<q/2$ pivot kept); U10 (Step 3 → RS62 citation + retained endpoints); U11 (Step 5: crux drum-roll cut, counterfactual re-import mechanism kept in two sentences) |
| Register fixes (Rule 1) | 15 | "machinery" ×2 (blocklist #4 died with the Purpose compression; #5 → "the weights of step (R5)"); "honest limitation"/"honesty points"/"honest pointwise" gone; "crux" sentence cut; "endgame" ×3 → "the parameter choice of Theorem~1.1" / "the audit of Section~\ref{sec:assembly}"; "is fatal" → precise power-of-$q$ statement by \ref; "with room" dropped; "real, not cosmetic" → "quantitative"; "conflated" → "merges"; "adjudicated form" and "every logarithmic factor is named" dropped; "is unaffected and remains true" → "is unaffected"; decorative \emph dropped on "empty", "fails", "not", "inside", "Here is where"; "this is pure finite group theory" deduplicated (home: post-statement paragraph) |
| Audit-log sweep | — | Lean identifiers (`sum_nonprincipal_normSq`, `decoupling_identity`, `decoupling_le`, `sum_even_characters`, `sum_odd_characters`) and the `DecouplingLemma.lean` path removed; repository filenames removed from running text (`proof-audit.md`, `boundary-conditions-audit.md`, `family-theorem-draft.md`); ONE terse footnote at the post-statement paragraph carries the Lean pointer (Appendix A.5), the formalization-scope fact (Step 3's Mertens input cited, not formalized) and the `freestanding-l2-lemma.md` derivation pointer; dates/adjudication vocabulary ("closed 17 August 2026", "adjudicated", "blind re-derivations") removed — closure facts now cited as "proved in Section~\ref{sec:gaps} (item (G1)/(G2))" |

## Deleted-fact ledger (every deleted/shortened math-bearing sentence)

**(a) duplicated elsewhere (cite):**
1. Purpose: "never mentions a congruence class other than $m \equiv n$,
   never the weight $\min(T, 2/|\log(m/n)|)$; $m \equiv -n$ / $mn
   \equiv \pm 1$ only proved empty resp. absent" → the post-statement
   ingredient paragraph (kept) + Steps 2 and 5, which prove exactly
   these facts.
2. B.1(b): sharp-cutoff exactness ($\operatorname{supp}\varphi \subset
   [-L/2,L/2]$ forces kernel support in $[-L,L]$, no $n > X$ occurs)
   → Lemma lem:trace, Step 1 ("terminating at $n \le X = \e^L$ by the
   bandwidth of $\varphi$ alone").
3. B.1: per-character formula $|\nu_\chi| \le B \approx l + 4\sqrt X$
   → (R2), Section 6 — the R19 keeper; cited here as "the
   per-character bound $B$ of (R2)".
4. Step 0 contrast: lem:diag's $O((\log q)^2/q)$ prime-power cost →
   lem:diag; the source-§7.3 "finitely many primes removed" uniformity
   check → the (G3) record, Section 7 (R11 disposition).
5. Step 1: "pure finite group theory" → post-statement paragraph.
6. B.5: "a flat $\ll l^2$ pointwise claim would be false on
   $\mathbb R^2$" → implied by the retained growth of $M(\tau)$; the
   (R2) statement in §6 carries its own parenthesis.
7. B.5: (G2) closure detail ("local derivation of both inner integrals
   and of the outer constant") → §7, (G2) record.
8. B.5: acyclicity story (one-directional chain source-(5.10) → (R5) →
   lem:offdiag; "the pair is a leaf") → §6 keeper (R6); one cross-ref
   sentence kept.
9. B.5: convergence size $\ll c_\varrho l/T$ absorbed by the
   $c_\varrho/r^2$ branch → retained verbatim in B.6's $\mathcal E_2$
   paragraph (the surviving telling).
10. B.6 (C64): $l = \ell(1+o(1))$ and the ratio cancelling the
    normalization → (G1) record, §7 (R15 keeper).
11. B.6 (C66): the scale-mixing diagnosis of the old $Ll/T$ ratio →
    (G1) record, §7.
12. B.6 "Retired justification": "no $mn \equiv \pm 1$ class enters
    the diagonal under $X < q/2$" → proved in Steps 2 and 5 of B.3.
13. B.6 (R19): $\sqrt X = (qT)^{\lambda/2}$ is a power of $q$ → (R2),
    §6.
14. B.7: "proof survives unchanged in the released version; checked
    against both pinned copies" → "Notes on the two primary sources"
    (R2-story keeper); proof-level citation retained in place.

**(b) standard derivation intentionally suppressed:**
15. Step 1: "a finite double sum, so the exchange is unconditional" —
    finite exchange of summation (kept as "exchanging the two finite
    sums").
16. Step 2: "a multiple of $q$ of absolute value $<q$ is $0$".
17. Step 3: the RS62 intermediate inequality with
    $E = -1.3325822\ldots$, the $\log x - 0.57 + 1/(2\log x)$ form,
    "the $+2$ cushion is quoted with margin", and the prime-power
    $O(1)$ clause of the sharp form — partial-summation arithmetic;
    all certified endpoints retained ($0.7554$, $\le \log x + 2$ for
    $x \ge 2$, $L(L+2)$, $L^2/2 + O(L)$).
18. B.1(a): $\nu_{X,\chi}$ is a function, not a measure; $d\nu$
    notational shorthand; pointwise square — read off the definitions
    in lem:trace.
19. B.1: "the Gevrey object is the window $\varphi$, not the
    Dirichlet polynomial" — read off the definitions.

**(c) process history:**
20. Purpose: the earlier-drafting cycle narrative +
    `proof-audit.md` §C5 pointer; the `[UNSURE]` register mention.
21. C57: the "No lemma of §4/§6 is used" correction log.
22. C59: "earlier versions quoted 1.5099…"; the
    `boundary-conditions-audit.md` §2.3 filename (band endpoints kept
    as "the largest computed roots").
23. B.5: "carried over unchanged"; "Two further honesty points";
    "closed on 17 August 2026 by two independent blind re-derivations
    and a blind adjudication"; "With the matching verified, this
    appendix is a validated decoupling of (R2)".
24. B.5 Verification numerics: the $q = 101$ check (99 characters,
    $\tau \in \{0, 1.7, 33.3\}$, $X \in \{45,60,100\}$,
    $\le 1.8\cdot10^{-14}$) — preserved in the repository
    (`freestanding-l2-lemma.md`, cited in the footnote); the Lean
    file path and three theorem names — Appendix A.5 mapping table.
25. B.6 heading: "closed accounting; adjudicated 17 August 2026".
26. C61: "(K∞−K_d)² … wrong algebra" / "an earlier version wrote
    $\mathcal E_1$ over $\mathbb R^2$" corrections log.
27. C62: the split-at-$|r|=1$ counterfactual narrative and the
    "quadratically in $\mathcal E_1$" mis-quote history.
28. C63: the version parenthetical around the interchange bound
    (found by external adversarial review, 23 Aug 2026).
29. C65: the withdrawn $\ll \ell^2L(qT)^{-K'}$ lattice-tail claim
    and its autopsy.
30. "Retired justification": the repository C.1/C.1$'$ route
    narrative.
31. B.7: the supersession history ("two-line pointer", "declared
    writing task through Version 2.2");
    `family-theorem-draft.md` filename ("the repository draft" kept
    as the citation).

**(d) must retain — retained or relocated:**
32. The matched-window requirement and its justification
    ($\iint_{\mathbb R^2}K_\infty^2\nu\nu'$ diverges: $K_\infty =
    L\Phi$, $\int\Phi^2 = 2\pi bL > 0$ against $\nu \asymp
    \log(q|\tau|)$; $I' \times I'$ would put omitted lattice points
    inside the window at distance zero) — RETAINED, rewritten as a
    positive specification instead of a corrections log (C61).
33. The Ψ₀ mechanics: $\int\psi \ge 2\|\varphi\|_1 \asymp L$ under a
    fixed-abscissa split; $\Psi_0$ enters linearly ($|\mathcal E_2|
    \ll L^2\Psi_0B\cdot BLl$; the $\Psi_0L$-term dominates $\Psi_0^2$
    whenever $\Psi_0 = o(L)$, the source's display $10\Psi_0^2 +
    6c_\varrho\Psi_0/h$); inflation factor $\asymp L/\log L$ —
    RETAINED as "The minimum is required: …" (R20).
34. The interchange growth bound $|\nu_{X,\chi}| \ll l + \sqrt X +
    \log(2+|\tau|/T)$ with its Chebyshev/archimedean justification —
    RETAINED verbatim (hostilely verified 2.4.1 prose; frozen
    relations).
35. Lattice-tail size $\asymp L^3l^2\Psi_0$, "not exponentially
    small", with the lattice-spacing geometry — RETAINED (the C65
    parenthetical it guarded against is deleted).
36. Formalization scope (Steps 0–2, 4–5 algebraic; Step 3's Mertens
    input cited, not formalized) — RELOCATED into the single
    footnote.
37. `freestanding-l2-lemma.md` full-derivation pointer — RELOCATED
    into the single footnote.
38. Numerical facts kept in place: band $\log q \in [7.06, 32.18]$
    at $\varepsilon_0 = 2$; $\varepsilon_0^* = 1.509810\ldots$;
    $0.7554$; constants $2$ and $6.3$; $2.08\sqrt X$; $3\pi/2$;
    $0.229\,l^2$.

## Sanctioned-edit candidates (statement-level; NOT executed)

1. Lemma F(iii)'s closing clause "— the bound does not depend on
   $\tau$ at all" restates the preceding "\emph{uniformly in $\tau \in
   \mathbb R$}" inside the frozen statement; one of the two could go
   in the restructured paper.
2. Lemma F(iv)'s trailing prose "which is exactly the majorant
   asserted in (R2), with an explicit constant" is positioning
   commentary inside a statement environment; a restructured paper
   would state the bounds and put the (R2) linkage in surrounding
   prose.

## Deferred / cross-unit notes

- B.4's pointer "the same threshold that Lemma~\ref{lem:offdiag}'s
  regime remark uses" pointed at a passage DELETED by the §4 unit
  (R10: the regime remark's keeper is the Scope note). Reworded here
  to "the scope discussion of Lemma~\ref{lem:offdiag}"; the assembly
  pass should confirm the §4 unit's final heading wording.
- B.6's back-reference "(the item B.5 declared open)" reworded to
  "(the convergence question stated in B.5)" — B.5 no longer uses
  declared-open vocabulary but still states the item.
- "class-blind majorant" retained: technical descriptor (the majorant
  carries no congruence-class information), not process narration.
- "(repository draft, Appendix C.1$'$)" retained in the B.6 heading:
  proved-in citation class, per the sample's round-2 precedent for
  "(repository draft, Appendix B.2/B.3)".
- The (G2)/(G1) item labels survive only as cross-references of the
  form "item (G2) of Section~\ref{sec:gaps}" / "proved in
  Section~\ref{sec:gaps} (item (G1))" — pointers, not narration.
