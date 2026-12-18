# Sample style pass — §4 (The averaged trace and second moment)

2.4.2 treatment applied to §4 of `latex/family-theorem.tex` (lines
1415–1992, extracted verbatim into `before.tex`). Contract:
`.claude/skills/math-prose/SKILL.md`; dispositions:
`repositioning/PROSE-INVENTORY.md` (§4 entries). Register model:
Hua–Yang arXiv:2608.16034v2, pp. 8–12 re-read before writing.

**Round 2 applied 27 Aug 2026** (external referee report
`external-review/referee_style_revision_review.pdf`, adjudicated in
`external-review/style-sample-critique-response.md`; amended skill
rules binding). Round-1 records below are kept as history; where
round 2 overrides a round-1 decision the override is recorded in the
round-2 section at the end.

## Verification (round 1)

- `python3 scripts/math_freeze_check.py before.tex after.tex` — **PASS**
  (all 4 lemma statements and all 10 display blocks byte-identical).
- `python3 scripts/prose_lint.py after.tex` — **zero blocklist hits,
  zero repeated n-grams, zero near-duplicate sentences.**

## Word count

| | total (`wc -w`) | prose only (linter strip) |
|---|---|---|
| before.tex | 4460 | 3221 |
| after.tex (round 1) | 3727 | 2606 |
| after.tex (round 2) | 3127 | 2129 |
| reduction (round 2 vs before) | −29.9% | −33.9% |

## Change classes

| class | count | sites |
|---|---|---|
| Version-history / process parentheticals deleted (V) | 12 | C23 ("not an unwritten citation, as earlier versions asserted"), C24 ("an earlier version offered as evidence"), C25 (the b-misreading forensics, 14 lines), C26 (opposite-sign-weight correction note), C27 ("Versions through 1.9 printed 8π"), C28 ("Earlier versions multiplied the two prime sums"), C29 (T-cap-split footnote history), C30 ("contrary to an earlier version… does NOT apply"), C31 ("an earlier reading could take…"), C32 (the O(log q) misprint autopsy, 8 lines), C33 ("Earlier versions wrote both as ε"), C34/R10 (the proof-end "Regime remark (worth stating)", 15 lines) |
| Repetitions cut to keeper (R) | 4 | R10: regime remark deleted, Scope note is the keeper (one proof-local clause retained: X < q/2 enters only in (iv)(a)); R3: 16π derivation kept, its version parenthetical cut; R7: b now defined once, misreading history gone, the 2π² over-estimate factor kept in one clause; proof's non-emptiness enumeration (q = 5/17/41/73) cut to a repository pointer — the frozen statement already prints the examples |
| Uneven-level compressions (U) | 2 | U1: lem:chars proof compressed to standard orthogonality + principal subtraction + parity split, both Lean footnotes kept; U5: the "C², in fact C^∞, being Gevrey-2; C²_c is all the explicit formula asks for" gloss cut to "φ ∈ C²_c" + the citation already present |
| Register fixes (Rule 1) | 13 | "engine" vocabulary neutralized ×3 (j₀-cycling engine, residue-choice engine, generalized-fiber cycling engine); emphatic capitals NOT/EMPTY/FIXED ×3; "load-bearing" → "the one the endgame uses"; "worth stating"; "with room to spare"; "the forward reference is harmless"; "literally"; "is there to exclude"; decorative \emph dropped on "absent"/"not" |

Facts relocated, not deleted, when their only home was a deleted
passage: the explicit endgame quantification (log q >
(2+ε₀)(log log q)² suffices) moved from the regime remark into the
Scope note; the A8-linkage of the 16π constant moved from the C27
parenthetical into the rate sentence; the 2π²-over-estimate relation
moved from the misreading history into the Notation paragraph's final
clause.

## Deferred / justified residuals

- **Nothing hit the freeze.** No prose fix required touching a
  display, statement, constant, or proof structure; no deferrals of
  that kind.
- Deleted with their narration (auditable here): the regime remark's
  restatement of λ = 1 − 1/log log q (defined at the endgame in §5);
  C32's re-derivation of *why* the old O(log q) figure was wrong in
  both directions; "the threshold q₀ genuinely depends on ε₀"
  (implied by the retained inequality).
- Retained numerics, per the task's no-information-loss rule, each in
  one clause with provenance (Rule 3 numerics clause): the
  closed-form window-functional verification (4/3 + 0.6429136/L,
  ≤ 8.9·10⁻¹⁶, `gevrey-window-functional.md`); the flat-top-limit
  checks (1.41088 vs 1.41111, 2–3% over 80,153 instances,
  `certificate-empirical-check.md` §3.2); the case-(iv) stress test
  (zero violations, q ≤ 10⁷, `case-iv-stress.md`). The linter's
  repetition report is empty, so no linter residuals to justify.
- lem:trace's opening "The adaptations are collected at the end."
  kept: it is structural information (Hua–Yang use the same device,
  "the form used in the shell calculation below").

## Three instructive pairs

**1. Version narration → fact (lem:diag, Import status):**

> Before: "The transfer of $\mathcal D$ to a Dirichlet character is
> \emph{not} an unwritten citation, as earlier versions of this
> article asserted: the source carries it out in its \S7.3, in the
> proof of its Theorem~E …"
>
> After: "The source carries the transfer of $\mathcal D$ to a
> Dirichlet character out in its \S7.3, in the proof of its
> Theorem~E …"

**2. Misreading forensics → definition (the constant b):**

> Before: "\emph{It is not the source's outer constant, and earlier
> versions of this article described it as one.} … (The quantity
> $2\pi bL$ is the source's $\int\Phi^2$, which is where the
> misreading came from.) … this is precisely the class of defect
> item~(G2) of Section~7 existed to catch …"
>
> After: "The weight displays of Lemma~4.4 and of step~(R5) below
> carry an outer constant $b$, defined by
> $b := L^{-1}\int\varphi^4 \in [1 - 2w/L,\,1]$: it is $L$-, $q$- and
> $\chi$-independent, equals $1 + O(1/L)$ for this article's window
> at $w = 1$, and $\int\Phi^2 = 2\pi bL$ by Plancherel."

**3. Duplicated regime remark → one clause (lem:offdiag, proof end):**

> Before: "Regime remark (worth stating): at the endgame choice
> $\lambda = 1 - 1/\log\log q$, $T = (\log q)^{2+\varepsilon_0}$ one
> has $X < q/2$ for large $q$ … so the classes of cases (i)--(iii)
> are EMPTY and the entire congruence burden is case (iv) via
> $mn = kq \pm 1$ — the reason its repair above is load-bearing. …"
> (15 lines, near-verbatim duplicate of the Scope note)
>
> After: "… it is the division by $Tl$, not the counting, that
> consumes $T \ge (\log q)^{2+\varepsilon}$; the hypothesis
> $X < q/2$ is used in the same-sign diagonal count of case (iv)(a)
> and nowhere else (see \emph{Scope of the uniformity claim} above)."

---

# Round 2 (27 Aug 2026) — referee findings applied

Every accepted finding of the external referee report applied per the
adjudication in `style-sample-critique-response.md`. The three
amended skill rules (prose-borne math frozen, deleted-fact ledger,
audit-log rule, dedup pass) were followed.

## Repairs (referee Tasks 1–2)

1. **FATAL case-(iii) relation restored** (per the referee's wording):
   "The far pairs $m \ge 2n$ in this class are treated by the
   residue-class argument used in case~(iv) below, with
   $a(n) := q - (n \bmod q)$." The pairs are no longer asserted to
   belong to case (iv).
2. **Exact source constants restored** in the Notation paragraph, one
   clause, framing kept: "a declared over-estimate: the source's
   (5.10) carries the outer factor $1/(2\pi^2)$ and the per-pair
   prefactor $|\alpha_n^\pm| \le \pi b L$, a composite weight of
   order $bL/\pi$, and the $2\pi bL$ written here, $2\pi^2$ times
   that, is stated as an upper bound."
3. **$\lambda(q)$ value restored** at the endgame use in the Scope
   paragraph: "$\lambda = \lambda(q)$ ($= 1 - 1/\log\log q$)" —
   the adjacent $\log q > (2+\varepsilon_0)(\log\log q)^2$
   calculation now has its input. (Document-level home remains the
   definition in §5; this is the referee-accepted parenthetical.)

## The nine strike/rewrite sentences (referee §3b) — all verified and done

1. "The adaptations are collected at the end." — struck (round-1
   justification for keeping it OVERRIDDEN by round 2).
2. The "Constant caveat" footnote — struck entirely.
3. Duplicated no-pole sentence (adaptation (b)) — struck; Step 1 is
   the home; (c) relabeled (b).
4. The 1.5038-vs-1.4111 forensic sentence — struck; the exact
   finite-$L$ taper factor kept with its citation (source Remark 5.9).
5. The repository-verifies passage — struck; numerics ledgered (d)
   below (round-1 "retained numerics" decision OVERRIDDEN).
6. The stress-test sentence — struck.
7. "They are harmless." — struck.
8. "Repair (a) is the one the endgame uses." — struck.
9. The post-"gives the lemma" repetitions of the uniformity/scope
   qualifications — struck; the Scope paragraph is the home.

## Audit-log sweep

- All 13 Lean-identifier footnotes replaced by ONE terse footnote at
  the first certified estimate (lem:trace, Step 3): "The identities
  and counting estimates of this section are formalized in Lean; see
  Appendix~\ref{app:gevrey}, A.5." (Round-1 "both Lean footnotes
  kept" OVERRIDDEN.)
- Repository filenames removed from main text:
  `g2-weight-import.md`, `g2g3-verification.md`,
  `gevrey-window-functional.md`, `certificate-empirical-check.md`,
  `case-iv-stress.md`, `boundary-conditions-audit.md`.
- Item/repair vocabulary removed: "item (G2)/(G3) … closed there" →
  "is proved in Section~\ref{sec:gaps}" (×2); "D2 repair", "ZMod
  bridge", "generalized-fiber", "end-to-end constant", "machine-
  checked" left with the collapsed footnotes; "Import status." label
  dropped.
- Register per the referee's table: "ported" → follows/adapted;
  "archimedean/prime half" → part; "failure mode … excludes" → "the
  bandwidth $\lambda < 1$ leaves no surviving power of $q$";
  "certificate consumes" → "certificate uses"; "weights … consumes" →
  "uses"; "so the excess is safe" → dropped (the upper-bound framing
  carries it); "Two repairs" → "Two arguments"; "the assembled bound
  is" → "giving a bound".
- Retained deliberately: "(repository draft, Appendix~B.2/B.3)" —
  citations to where the conductor-uniform estimates are proved
  ("proved in" class; not flagged by the referee); "Lemma~F
  certifies the (R2) majorant" (the certificate is a defined object
  of the article).

## Dedup pass (run after tightening; point → single home)

- $(\varphi(q)-1)/(q-2) = 1$: prose home = Step 3(i) of lem:trace
  (first use, computation needs it); the frozen statements of
  lem:chars/lem:diag keep their occurrences. Removed from: lem:chars
  proof end, lem:diag proof opening (now "weight exactly $1$"),
  adaptation (b) (now cites Step 3, class (i)). 5 → 2 prose-free
  homes + statements.
- Pole/$\Pi_X$ absence: home = Step 1; adaptation-(b) duplicate
  struck.
- "Prime part has no source analogue": home = lem:trace proof
  opening; "no counterpart" duplicate in the adaptation struck.
- $T$-uniformity vs $T \ge (\log q)^{2+\varepsilon}$ floor: home =
  Scope paragraph; post-proof repetition struck.
- Same-sign diagonal phenomenon: the proof's duplicate explanation
  (χχ-product parenthetical) removed; the proof now states the class
  and proves the bound. **DEFERRED/FLAGGED:** the referee wants the
  miniature proof out of the STATEMENT of lem:offdiag; the statement
  is frozen content (checker + skill rule), so that half needs a
  sanctioned statement edit in the full-manuscript pass — do not
  apply mechanically.

## Deleted-fact ledger (round 2; every deleted/shortened math-bearing sentence)

**(a) duplicated elsewhere (cite):**
1. "No pole, so the source's $\Pi_X$ density and its
   $\ll L^2\sqrt X$ estimate do not occur" → Step 1 of lem:trace
   (the $\ll L^2\sqrt X$ clause described source-side material with
   no counterpart here).
2. "their principal-subtracted numerator $\varphi(q)-1 = q-2$ makes
   the diagonal coefficient of Lemma lem:diag exactly $1$"
   (lem:chars proof) → statement of lem:diag.
3. "weight $[\varphi(q)-1]/(q-2) = 1$" (lem:diag proof) → statement
   of lem:diag; kept as "weight exactly $1$".
4. Coefficient formula restated in adaptation (b) → Step 3(i).
5. "This step has no counterpart in the source paper" → lem:trace
   proof opening.
6. "Repair (a) is the one the endgame uses" → the (b)-clause "(not
   at the endgame, where the divisor loss …)" and the Scope
   paragraph.
7. Post-"gives the lemma" sentences (uniform in $T \ge 1$ at fixed
   $\lambda < 1$; division by $Tl$ consumes the floor; $X < q/2$
   only in (iv)(a)) → Scope paragraph, verbatim content.
8. "the $\chi\chi$-product has no diagonal restriction; $m \ne n$
   belongs to the $\chi\bar\chi$-product" (proof parenthetical) →
   statement of lem:offdiag (frozen).
9. "The 1.5038-versus-1.4111 measurement of Section sec:setup
   re-derives …" → the measurement lives in §sec:setup; the exact
   taper factor $a^2(1+\lambda_1^2/3)/(b+\lambda_1^2 J_T)$ kept
   with its citation (source Remark 5.9).
10. "it is the slowest-decaying error in the assembly" → the A8 /
    threshold discussion of §sec:setup cited in the retained rate
    sentence.
11. Composite-$q$ primitive-character variant (footnote) → the
    $1 + O(1/q)$ composite coefficient retained in adaptation (b).

**(b) standard derivation intentionally suppressed:**
12. Trivial bound $\sum_{n\le X}\Lambda(n)/\sqrt n \le \log X(2\sqrt X+1)$
    (footnote) — partial summation.
13. Explicit certified constants $(\log 4+4)$ and the assembled
    case-(iii) bound $4\log(2X)[\log X(X/q{+}1)(2{+}\log q) +
    (1{+}\log X)(\log 4{+}4)X/q]$ (footnotes) — absorbed by the
    stated $\ll$ shapes.
14. $\sqrt{1+\log X}$ second-factor remark (footnote) — absorbed
    by $\ll$; either certified variant suffices for the display.
15. Residue-root enumeration detail ($r = \pm 1$ always, two more
    iff $q \equiv 1 \pmod 4$; $m^2 \equiv 1$ forces $m = 1$ with
    $\Lambda(1) = 0$; one representative per class under
    $X < q/2$) — compressed per the referee to "at most four residue
    classes; at most one nonzero $\Lambda$-weighted representative
    $m$ survives, and it satisfies $m^2 \ge q-1$", which is all the
    displayed bound uses.
16. "eight instances for $q < 400$" — elementary enumeration;
    non-emptiness already witnessed in the frozen statement
    ($q = 5, 17, 41$).

**(c) process history:**
17. "The adaptations are collected at the end."
18. The Constant-caveat footnote (two machine-checked steps compose
    the sharpened constant; nothing below depends on which).
19. Stress-test narration (zero violations $q \le 10^7$,
    adversarial $q$/$X$-selection; `case-iv-stress.md`).
20. "They are harmless."
21. (G2)/(G3) closure records and repository pointers
    (`g2-weight-import.md`, `g2g3-verification.md`,
    `boundary-conditions-audit.md` §4.2).
22. The 13 Lean theorem-name inventories — certification survives as
    the one terse footnote; the display↔theorem correspondence
    remains in the repository and Appendix A.5 of the article.

**(d) must retain — relocated:**
23. Closed-form window-functional verification ($m(\lambda)$ in
    closed form; finite-$L$ rate $4/3 + 0.6429136/L + O(L^{-2})$;
    agreement $\le 8.9\cdot10^{-16}$ vs independent quadrature) →
    verification appendix / supplementary note, queued for the
    full-manuscript pass; content preserved in
    `gevrey-window-functional.md`.
24. Flat-top-limit checks ($1.41088$ vs $m(0.9) = 1.41111$; 2–3%
    over 80,153 per-character instances) → same target; preserved in
    `certificate-empirical-check.md` §3.2.
25. Exact source constants $1/(2\pi^2)$, $|\alpha_n^\pm| \le \pi bL$
    → RESTORED in the Notation paragraph (repair 2 above).
26. $\lambda(q) = 1 - 1/\log\log q$ → RESTORED as the endgame
    parenthetical (repair 3 above).
27. Case-(iii) relation "treated by the residue-class argument used
    in case (iv)" → RESTORED (repair 1 above).

## Verification (round 2)

- `python3 scripts/math_freeze_check.py before.tex after.tex` —
  **PASS** (all 4 lemma statements and all 10 display blocks
  byte-identical).
- `python3 scripts/prose_lint.py after.tex` — **clean** (exit 0; zero
  blocklist hits, zero repeated n-grams, zero near-duplicate
  sentences).
- Case-(iii) and constants passages re-read against the referee's
  repair wording; both match. The $\lambda(q)$ parenthetical sits
  beside the $\log q > (2+\varepsilon_0)(\log\log q)^2$
  calculation that uses it.

---

# Round 3 (27 Aug 2026) — second referee round applied

Inputs: `external-review/referee_report_revision_protocol_round2.pdf`
(7 pp., verdict "APPLY WITH THE FOLLOWING AMENDMENTS"), the round-2
amendments in `.claude/skills/math-prose/SKILL.md` (refined deletion
rule, terminology rule, fixed vocabulary map — binding), and
`repositioning/SANCTIONED-EDITS.md` (statement-side items queued,
statements stay frozen).

## The two SERIOUS round-2 regressions — repaired

1. **Case (iii), assembled inequality restored** (referee defect 9).
   "a bound of the shape" replaced by the exact intermediate
   estimate, as inline math in the proof:
   $4\log(2X)[\log X(X/q{+}1)(2{+}\log q) +
   (1{+}\log X)(\log 4{+}4)X/q]$, introduced by "the case contributes
   at most". The $(\log 4+4)$ provenance returns as inline prose,
   split across its two homes: case (ii) now ends "; the composed
   constant of this assembly is $\log 4 + 4$", and case (iii) refers
   the tail to "the assembly of case~(ii) with its constant
   $\log 4 + 4$". No footnote, no Lean identifiers, no new display
   (the freeze forbids new display blocks).
2. **Case (iv), Cauchy–Schwarz support restored** (referee defect
   10). "Cauchy--Schwarz in $m$ against the $\bar m$-cycling
   average" replaced by the explicit counting statement (per the
   skill's terminology rule — the coined term is eliminated, not
   redefined): the $m \le X$ are grouped by the least positive
   residue $v$ of $\pm\bar m \pmod q$; each fiber lies in the single
   residue class $m \equiv \pm\bar v \pmod q$ (prime $q$, the
   standing hypothesis; composite $q$ would spread the $v = 0$
   fiber), hence has $\le X/q+1$ elements with $r(m) = v$ on it,
   giving $\sum_{m\le X} r(m)^{-1} \le (X/q+1)\sum_{0<v<q}v^{-1}
   \le (X/q+1)(2+\log q)$; Cauchy–Schwarz then follows as displayed.
   The sharpness fact restored as prose, no Lean names: the same
   estimate with a second factor larger by $\sqrt{1+\log X}$ (half a
   log-power) still suffices for the lemma's three-term
   $\ll$-display, while the stated form gives the displayed rate.

## The referee's 15 strikes/replacements — disposition

| # | strike | disposition |
|---|---|---|
| 1 | $\mathcal T_q$ notation-management | **DEFERRED** — the parenthetical sits inside the frozen statement of lem:trace; queued (SANCTIONED-EDITS item 5) |
| 2 | "repository draft … not this article's B.2, which is Lemma F" | DONE — disambiguation clause dropped, clean citation "(repository draft, Appendix~B.2)" kept |
| 3 | finite-sum remark + "(stated next; …)" | DONE — Step 3 opens "By Lemma~\ref{lem:chars}," |
| 4 | "survives the family average verbatim" | DONE — "averaging over the family produces" |
| 5 | "a fatal power of $q$ at this bandwidth" | DONE — "$O(\sqrt X) = O((qT/2\pi)^{\lambda/2})$ pointwise — a positive power of $q$, against a main term $\asymp Tl$ polylogarithmic in $q$" |
| 6 | source-audit archaeology sentence | DONE — "(v1: \cite[\S7.3, proof of Thm.~E]{paper}, the citation for the per-character detail used below; the statement is \cite[Thm.~B]{AF26} in the released version)" |
| 7 | "anti-conservative" / "endgame margin" | DONE — comparison stated mathematically; $3.7\cdot10^{-3}$, $0.217$, factor $\approx 60$ all retained |
| 8 | Montgomery–Taylor excursus | DONE — moved intact to its own \emph{Remark.} paragraph after the Notation paragraph |
| 9 | "declared over-estimate" | DONE — the inequality stated ($1/(2\pi^2)$, $|\alpha_n^\pm| \le \pi bL$, $2\pi bL = 2\pi^2 \cdot bL/\pi$) with its admissibility (enters every estimate as an upper bound) |
| 10 | examples $q=5,17,41$ in lem:offdiag statement | **SKIPPED** — statement frozen; SANCTIONED-EDITS item 2 |
| 11 | lem:offdiag final sentence ("standalone"/"endgame regime") | **SKIPPED** — it is inside the statement environment; queued (SANCTIONED-EDITS item 6) |
| 12 | "We state and use the lemma on $X<q/2$…" | prose reworded ("The lemma is stated and used on $X<q/2$: at the parameter choice of Theorem~1.1 …"); the statement-promotion half is SANCTIONED-EDITS item 1, untouched |
| 13 | "a matter of scope, not of validity" | DONE — defensive clause dropped; "not a consequence of Lemma~F, which proves the (R2) majorant" + the (R5)/(5.10) provenance kept |
| 14 | "the certificate uses it as a fraction of" | DONE — "normalized by the average zero count $\avg N \asymp Tl/2\pi$" |
| 15 | "Two arguments, either sufficient." | proof side DONE — argument (a) is now the proof ("The weight itself supplies the saving: …"); (b) is one subordinate parenthetical sentence at the end of case (iv), with its unavailability at Theorem~1.1's parameter choice and the two-$o(1)$ distinction retained. Statement-side demotion is SANCTIONED-EDITS item 4 |

## Global vocabulary sweep (skill's fixed map; prose only)

- "endgame" ×4 in prose → "the parameter choice of Theorem~1.1" /
  "that parameter choice" (lem:diag proof, Scope ×2, case (iv)(b)).
- "standalone" ×3 in prose → "the third term $(\log qX)^3$" (case
  (i) parenthetical, case (iv) diagonal; the case-(iii) occurrence
  became plain "a $(\log q)^3$-term" beside the restored exact
  bound).
- "certificate/certifies" ×2 → "Lemma~F … proves the (R2) majorant";
  "normalized by the average zero count".
- "fatal power" → precise insufficiency (strike 5).
- "declared over-estimate" → inequality + admissibility (strike 9).
- "cycling average" → explicit fiber-counting statement (repair 2).
- Also: "at polylog $T$" → "for $T \le (\log q)^{O(1)}$"; "the one
  sub-argument" → "the only step"; "all four classes are live" →
  "all four congruence classes are nonempty".
- **Statement-frozen survivors** (not touchable this pass):
  "standalone" ×2 and "endgame regime" ×1 in lem:offdiag's
  statement; the $\mathcal T_q$ parenthetical in lem:trace's
  statement. All queued in SANCTIONED-EDITS (items 1/2/4/5/6).

## Dedup / compression (referee Task 4)

- Residue-class spacing exposition compressed (case (i)): "there are
  at most $X/q+1$ integers $m \le X$ with $m \equiv n \pmod q$" —
  the spacing explanation suppressed as standard, the count kept.
- Prime-family-averaging point: the adaptations-paragraph occurrence
  (the referee's dispensable one) removed; homes remain the proof
  opening and Step 3. Adaptation (b) keeps the pointwise size fact
  (now exact: $O((qT/2\pi)^{\lambda/2})$) and the prime-$q$ /
  composite-$q$ coefficient facts.
- $X < q/2$ described once in prose (Scope paragraph); the statement
  occurrence is frozen; the case-(i)/(iv) occurrences are uses.

## Deleted-fact ledger (round 3)

Every deleted or shortened math-bearing sentence, classified:

1. "not this article's B.2, which is Lemma~F" — (c) editorial
   disambiguation; the citation itself retained.
2. "The family average is a finite sum, so it may be taken inside" —
   (b) standard (finite exchange of summation).
3. "(stated next; its proof uses nothing from this lemma)" — (c)
   forward-reference management; lem:chars' proof is visibly
   self-contained (standard orthogonality).
4. "it is the family average that reduces it, by orthogonality, to
   Step~3's two congruence contributions" — (a) duplicated: proof
   opening ("estimated on the family average") and Step 3 itself.
5. "the structured per-character proof … is compressed there to six
   lines, so v1 remains the citation" — (c) publication archaeology;
   the operative citation (v1 \S7.3, proof of Thm.~E) retained in
   the replacement.
6. "anti-conservative" — (c) register; the full quantitative
   comparison retained.
7. "spaced $q$ apart, so there are at most $X/q+1$ of them" — (b)
   standard; the count $X/q+1$ retained.
8. "The restriction is a matter of scope, not of validity" — (c)
   defensive narration; what is proved and under which hypotheses
   is stated by the surrounding retained sentences.
9. "Two arguments, either sufficient." — (c) framing; both
   arguments' mathematical content retained (see strike 15).
10. MT parenthesis — nothing deleted; relocated to the Remark
    paragraph (destination named).
11. "declared over-estimate" sentence — (d) reworked in place: all
    three constants and the upper-bound admissibility retained.

Facts RESTORED this round (net additions): the case-(iii) assembled
inequality with the $(\log 4+4)$ provenance; the case-(iv) fiber
statement, prime-$q$ condition, $\sum r(m)^{-1}$ bound, and the
$\sqrt{1+\log X}$ sharpness fact.

## Verification (round 3)

- `python3 scripts/math_freeze_check.py before.tex after.tex` —
  **PASS** (all 4 lemma statements and all 10 display blocks
  byte-identical; no new frozen-class blocks — the restored
  case-(iii) inequality is inline math, as in before.tex's
  footnote).
- `python3 scripts/prose_lint.py after.tex` — **clean** (exit 0;
  zero blocklist hits, zero repeated 6-grams, zero near-duplicate
  sentences).
- Grep sweep for the fixed-map vocabulary: zero hits in prose; the
  only remaining hits are inside the frozen lem:offdiag/lem:trace
  statements (queued).
- Both SERIOUS restorations re-read against before.tex ll. ~452,
  ~472, ~501–512: the mathematical content matches (inequality
  byte-identical modulo the `\bigl`-free bracketing of the source
  footnote; fiber/sharpness facts restated without Lean
  identifiers).

## Word count (round 3)

Method: `wc -w`, and prose-only = `prose_lint.strip_tex` token count
(inline math counts as one token `M`). The round-2 prose column used
a variant strip and is not directly comparable; the before.tex
column below is recomputed with the same method for a fair delta.

| | total (`wc -w`) | prose tokens (strip, with M) | prose words (strip, no M) |
|---|---|---|---|
| before.tex | 4460 | 3440 | 2980 |
| after.tex (round 3) | 3216 | 2328 | 1956 |
| reduction | −27.9% | −32.3% | −34.4% |

after.tex grew by 89 words over round 2 (3127 → 3216): the two
SERIOUS restorations and the fiber-counting statement add
mathematics; every referee strike removes only prose.
