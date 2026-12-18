# Final audit of v2.4.2 — Phase 3: the cross-unit information-preservation audit

**Date:** 2026-09-04 23:49. **Object:** the deleted-fact ledgers of the
2.4.2 full style pass (26–28 August 2026) checked against the surviving
text of `latex/family-theorem.tex` at Version 2.4.3 (3735 lines, read in
full for this audit). The 2.4.2 → 2.4.3 delta is `audit-242/PHASE1-statements.md`
and was held against the ledgers wherever it moved a ledgered fact.

## A. Method

Ledger files read in full (fourteen):

`repositioning/fullpass/PROTOCOL.md`, `repositioning/PROSE-INVENTORY.md`
(the repetition stories R1–R21 and the blocklist table),
`repositioning/SANCTIONED-EDITS.md`, `repositioning/OUTLINE.md`, and the
per-unit `NOTES.md` of `s01-setup`, `s03-zeroside`, `s05-assembly`,
`s06-reduction`, `s07-gaps`, `s08-methodology`, `s09-partII`, `s10-strip`,
`appA-gevrey`, `appB-R2`, `appC-HLS`, `appD-MT`, `notes-sources`, plus
`repositioning/sample-s4/NOTES.md` (three rounds of ledger).

Procedure per entry: locate the fact at the destination the ledger names;
if absent there, grep the whole manuscript; classify KEPT / WEAKENED /
LOST. In addition, each unit's `orig.tex` was diffed against its
`section.tex` (to catch deletions the ledger does not mention), and each
`section.tex` was matched line-by-line against the current manuscript (to
catch losses in reassembly). That last check is clean: every unit line
absent from the manuscript is a documented 2.4.3 edit — A6 `D₀ ≤ T` →
`D₀ ≤ T/4`, the theoremstar → numbered theorem plus *Status* paragraph,
the Lean count 70 → 163, M12's "five" → "repeated documented rounds",
M4/M5 label changes, and the five orphan bibliography entries removed
under M7. No unit output was dropped or garbled in assembly.

Entry counts by class (numbered ledger items; s01's class (c) is one
bundled entry covering twelve deletions):

| unit | (a) | (b) | (c) | (d) | verified in full (a)+(d) |
|---|---|---|---|---|---|
| s01-setup | 8 | 3 | 1 (12 sites) | 7 | 15 |
| s03-zeroside | 5 | 1 | 7 | 3 | 8 |
| s05-assembly | 1 | 0 | 4 | 2 | 3 |
| s06-reduction | 4 | 1 | 6 | 2 | 6 |
| s07-gaps | 13 | 2 | 6 | 4 | 17 |
| s08-methodology | 5 | 0 | 2 | 2 | 7 |
| s09-partII | 0 | 0 | 0 | 2 | 2 |
| s10-strip | 3 | 0 | 8 | 1 | 4 |
| notes-sources | 3 | 0 | 1 | 0 | 3 |
| appA-gevrey | 2 (+1 a/b) | 0 | 2 | 2 | 5 |
| appB-R2 | 14 | 5 | 12 | 7 | 21 |
| appC-HLS | 5 | 4 | 1 | 0 | 5 |
| appD-MT | 2 (+3 a/b) | 5 | 3 | 0 | 5 |
| sample-s4 (r2+r3) | 12 | 7 | 12 | 7 | 19 |
| **total** | **77 (+4 a/b)** | **28** | **65** | **39** | **120** |

Class (b) and (c) entries (93) were spot-checked for misclassification —
a "standard derivation" that is project-specific, or "process history"
carrying a mathematical fact.

## B. Findings — every LOST and WEAKENED entry

| unit | ledger entry (verbatim) | deleted text | where it was to survive | what survives | proposed fix |
|---|---|---|---|---|---|
| sample-s4, round 2, (d)24 | "Flat-top-limit checks ($1.41088$ vs $m(0.9) = 1.41111$; 2–3% over 80,153 per-character instances) → same target; preserved in `certificate-empirical-check.md` §3.2." | the measured second-moment functional against its closed form at $\lambda = 0.9$, and the spread of the per-character instances | "verification appendix / supplementary note, queued for the full-manuscript pass" | **LOST.** No occurrence of `1.41088`, `80,153` or the 2–3% figure anywhere. §1 l. 240 keeps only the *closed-form* proportional-taper comparison "$1.5038$ against $m(0.9) = 1.4111$", which is a different statement (two conventions' limits, not measurement against prediction). Repository home intact (`certificate-empirical-check.md` §3.2). | Restore one Rule-3 numerics clause where the functional is stated — lem:diag's proof or §1's ramp footnote: "the finite-$q$ value $1.41088$ against $m(0.9) = 1.41111$, and 2–3% agreement over 80,153 per-character instances (repository)". Alternatively create the verification appendix the ledger assumed. |
| sample-s4, round 2, (d)23 | "Closed-form window-functional verification ($m(\lambda)$ in closed form; finite-$L$ rate $4/3 + 0.6429136/L + O(L^{-2})$; agreement $\le 8.9\cdot10^{-16}$ vs independent quadrature) → verification appendix / supplementary note, queued for the full-manuscript pass" | the closed form, its finite-$L$ rate, and the agreement with independent quadrature | same (uncreated) appendix | **WEAKENED.** The rate constant survives, but only inside Appendix D.5 (l. 3432, "against $4/3 + 0.6429136/L$ for the flat profile") with its provenance clause (l. 3429); $m(\lambda) = 1/\lambda + \lambda/3$ survives in lem:diag. The agreement figure $8.9\cdot10^{-16}$ is gone, and appD's own quadrature figure ($6.7\cdot10^{-16}$ at six $\lambda$) was compressed into D.8's repository pointer — so the article nowhere states that either closed form was checked numerically. | Add half a clause to D.5 or lem:diag: "both closed forms agree with independent quadrature to $<10^{-15}$ (repository)". Low cost, restores the (d) classification's intent. |
| s08-methodology, "Relocation IN (keeper duty)" row | "new paragraph *Dependency structure.*: the acyclicity story (Lemma F removes (R2) from the earlier draft's cycle **per Appendix B.5**; …) — wording carried over from §7's (G2) block" | — (relocation, not deletion) | §8 as the acyclicity keeper | **WEAKENED cross-reference.** §8 l. 2087 asserts "Appendix~B.5 records that Lemma~F removes (R2) from the cycle of the earlier draft", but the appB unit deleted exactly that recap from B.5; B.5 now says the opposite direction ("the acyclicity … is recorded in Section~\ref{sec:reduction}", l. 2648–2650). The pointer chain is §8 → B.5 → §6. The fact itself is safe (B.3 Step 5, "the dependence Lemma F removes"; §6's Decoupling paragraph in full). | In §8 replace "Appendix~B.5 records that" with "Lemma~F removes \textup{(R2)} from the cycle of the earlier draft (Appendix~B.3, Step~5), and". |
| s08-methodology, (a)5 | "'five documented rounds' told once (comparison paragraph); the quality-control paragraph says 'repeatedly' (count kept single)" | the count of adversarial rounds | §8 comparison paragraph | **WEAKENED, deliberately.** l. 2107 now reads "repeated documented rounds"; the count is gone. Phase 0's M12 removed it on the ground that "five" had been overtaken by the 2.4.1 and three style rounds. | None. Recorded so the ledger and the text agree. |

Nothing else in the 120 class-(a)/(d) entries is missing or altered:
**117 KEPT, 2 WEAKENED (+1 relocation-integrity WEAKENED), 1 LOST.**

### Counts per unit

| unit | KEPT | WEAKENED | LOST |
|---|---|---|---|
| s01-setup | 15 | 0 | 0 |
| s03-zeroside | 8 | 0 | 0 |
| s05-assembly | 3 | 0 | 0 |
| s06-reduction | 6 | 0 | 0 |
| s07-gaps | 17 | 0 | 0 |
| s08-methodology | 6 | 1 (+1 ledger row) | 0 |
| s09-partII | 2 | 0 | 0 |
| s10-strip | 4 | 0 | 0 |
| notes-sources | 3 | 0 | 0 |
| appA-gevrey | 5 | 0 | 0 |
| appB-R2 | 21 | 0 | 0 |
| appC-HLS | 5 | 0 | 0 |
| appD-MT | 5 | 0 | 0 |
| sample-s4 | 17 | 1 | 1 |
| **total** | **117** | **2 (+1)** | **1** |

Two destinations named by ledgers are wrong although the fact survives
elsewhere (both scored KEPT): appB (a)10 sends $l = \ell(1+o(1))$ to the
(G1) record in §7, where it is not stated — its home is §1's $T$-range
audit, "$l = \log q + O_A(\log\log q)$" (l. 496–497); and s01 (a)7 sends
the record-claim story to §2, which no longer carries it — its home is
the Positioning paragraph of the extended summary, with the
literature-search citation (l. 140–150), after Phase 0's M1.

## C. Class (b) and (c) spot-check

Four findings; the remaining 89 classifications are defensible.

1. **(b), sample-s4 round 2 #15 — a project-specific step suppressed as
   standard.** The residue-root enumeration ("$r = \pm1$ always, two more
   iff $q \equiv 1 \pmod 4$; $m^2 \equiv 1$ forces $m = 1$ with
   $\Lambda(1) = 0$; one representative per class under $X < q/2$") was
   compressed, at the referee's request, to "There are at most four
   residue classes $r$ with $r^2 \equiv \pm1$, and under $X < q/2$ at
   most one nonzero $\Lambda$-weighted representative $m$ survives"
   (ll. 1531–1535). Four classes with at most one representative each
   gives at most *four* survivors; the reduction to *one* uses the
   suppressed pairing ($r=1$ is killed by $\Lambda(1) = 0$, $r = q-1 > X$,
   and of the two roots of $r^2 \equiv -1$ exactly one is $< q/2$). That
   is not textbook. No bound is at risk — "at most four" gives the same
   $\ll (\log q)^2q^{-1/2}$ up to a factor 4 — but the sentence as printed
   asserts more than the text supports. Fix: either restore the clause or
   write "at most four … representatives", which suffices.
2. **(c), s01 #12 (C13, "the Table-3 removal note").** The note explaining
   that the comparison table was withdrawn was deleted as process history;
   the numbering was never re-flowed, so the article now prints Tables 1,
   2, 4, 5. Phase 0 (M1, M2) repaired the dangling *references* to Table 3
   but not the gap. Fix: renumber Table 4 → 3 and Table 5 → 4 (five sites carry the
   literal strings: ll. 561, 1607, 1641, 2385, 3497).
3. **(c), sample-s4 round 3 #1.** The deleted disambiguation "not this
   article's B.2, which is Lemma~F" was the only guard against a real
   collision: the article cites "(repository draft, Appendix~B.2)" at
   l. 1184 while its own B.2 is Lemma F's statement. Low severity; PHASE1
   §C.1 already queues replacing the repository citations with standard
   references, which dissolves it.
4. **(c), s03 #10 (the A6 numeric check).** The deleted repository record
   was "$D_0 < T/2$ for every $q \ge \e^3$ and every $\varepsilon_0 \ge 0$"
   (`boundary-conditions-audit.md` §5.1). 2.4.3 tightened A6 to
   $D_0 \le T/4$, so the deleted record no longer certifies the condition
   the article now states; what remains in the text is asymptotic
   ($D_0/T \to 0$; limit $9/64$ at $\varepsilon_0 = 0$). The condition does
   hold — $D_0/T = (L/\log q)^2(3/8)^2(1+\varepsilon_0/4)^2$ with
   $L < \log q$ throughout the range, hence $< 0.141$ — but the
   finite-$q$ record behind it should be re-run at $T/4$ and the §1
   footnote re-pointed. Bookkeeping only.

Cross-cutting note (not a finding against any one ledger): five units
(s03, s05, s06, appB, sample-s4) send collapsed Lean identifiers to "the
claim↔declaration mapping in Appendix A.5". A.5 carries a *file*-level
map (twelve files with their sections; one identifier, `lemma44_total`),
not a declaration-level one. Phase 0 already records the compact Lean
mapping table as queued for the restructure; the identifier names are in
the Lean project, and all seven identifiers still named in the tex were
verified to exist there in Phase 0.

## D. Keeper-map verification (the cross-section stories)

Each story checked for (i) exactly one full telling, (ii) the home
carrying everything the deleted occurrences carried.

- **R1, the (G1)–(G3) closure story → §7.** Home complete: the three item
  names, the 17 August 2026 date, the derivation of each item, the
  (G1) error display with $\Psi_0$, $\bar B_I^2 \le 0.229l^2$ and
  $\log T = (2+\varepsilon_0)\log\log q$, the three (G1) conditions, the
  three (G2) qualifications, both (G3) restrictions, and the
  internal-work caveat. The other sites carry pointers plus, in the
  Theorem-1.1 *Status* paragraph, a summary enumeration of the three items
  (s01's sanctioned-edit candidate 1, deliberately not executed). Nothing
  the deleted occurrences carried is missing from §7.
- **R2, the AF26 v1/v2 provenance formula → "Notes on the two primary
  sources".** Home complete (p.1 quote in full; v2 → release chain;
  Theorem-B scope; the four v1-only items; the full renumbering table;
  the "no imported statement changed mathematically" verdict). §8, the
  abstract, the extended summary and both bibitems carry one clause or a
  pointer each. The successor relation deleted from the `paper` bibitem
  survives in the abstract (l. 76–77), the extended summary (l. 99–100)
  and Notes ¶1.
- **8π → 16π → lem:offdiag's *Scope of the uniformity claim*.** The
  PROTOCOL assigned this keeper to Appendix C "where it is derived"; the
  appC unit correctly refused, on the ground that the story does not occur
  in Appendix C at all (which derives the unrelated $C_{\mathrm{HLS}} = 16$)
  and that the inventory's R3 puts it at the scope note. Verified: the
  derivation ($(\log qX)^3 \approx 8(\log q)^3$, normalisation by
  $\avg N \asymp Tl/2\pi$, $2\pi\cdot 8 = 16\pi$, and the
  $\varepsilon_0 = 1$ specialisation) is at ll. 1443–1452 and nowhere
  else; §1 quotes the number in the one erratum sentence with a `\ref`
  (ll. 398–404); §5 keeps one identifying clause (ll. 1615–1621). The
  keeper map's own error is the finding; the text is right.
- **Acyclicity → contested, told twice.** The PROTOCOL overrode the
  inventory's §6 assignment in favour of §8; the s06 unit executed the
  inventory (a full *Decoupling* paragraph, ll. 1775–1790: one-directional
  chain, Lemma F's three ingredients, the named excluded cycle, the
  acyclicity-versus-weight-correctness distinction, the leaf claim) and
  the s08 unit executed the PROTOCOL (a two-sentence *Dependency
  structure* paragraph relocated in from §7, ll. 2087–2093). Result: two
  homes, one full and one recapping, plus cross-references in B.5 and
  (G2). No fact is lost — §6 carries strictly more than §8 — but Rule 2 is
  violated and §8's pointer into B.5 is stale (finding B.3). Fix: cut §8
  to one sentence plus `\ref{sec:reduction}`, keeping §6 as the home.
- **R4–R21 (the remaining eighteen stories).** All verified single-homed
  as assigned, with the home complete: the two bridge normalisations
  (remark), the $T$-range audit (§1 robustness paragraph, the remark
  compressed to claim + `\ref` with the $A+1$ fact retained), the constant
  $b$ (defined once in §4, derived in (G2)), the $l$ versus
  $\ell_{1,\chi}$ reconciliation (lem:diag, with (G3)(c) compressed and
  the factor $\approx 60$ retained in both), the ramp convention (§1),
  the $X < q/2$ scope (the Scope note), coprimality (B.3 Step 0), the
  paired (G2)/(G3) closers, B.7's supersession, the scale-mixing
  supersession ((G1), stated positively), Lemma F's ingredient list
  (post-statement paragraph; Table 5's row is the sanctioned abbreviation),
  "$B$ is a power of $q$" ((R2)), the $\Psi_0$ envelope story (B.6, with
  "The minimum is required" and the $L/\log L$ inflation retained), and
  the AF26 Theorem-A constants (Appendix D intro; the second full telling
  inside theoremMT's frozen status note is queued, not executed).
- **Table 4** (uniformity at $\lambda(q)$): all six rows present, every
  cell's mathematics intact; the only cell-level deletions are the Lean
  identifiers and the audit labels "(adjudicated accounting)" and
  "(G1) closure", the latter replaced by the plain
  `Section~\ref{sec:gaps}` pointer. Row 3 gained content (the coined
  "$\bar m$-cycling" was replaced by the explicit fiber-count statement).
- **Table 5** (Appendix D's inherited objects): byte-identical to
  `orig.tex`; all ten rows present, and each row's claim survives 2.4.3
  (Lemma 4.4's new hypotheses are profile-free, and D.1(iv)'s
  $\lVert(\varphi^2)'\rVert_1 = 2$ still supports the (G2)/(G3) row).
- **Lemma 4.4 case (iv)** (the site flagged as historically lossy): fully
  intact and stronger than in 2.4.1 — the weight saving $mn \ge q-1$ with
  its $L/\log(mn) = O(1)$ justification, the fiber grouping by the least
  positive residue $v$ of $\sigma\bar m$, the prime-$q$ condition with the
  composite-$q$ counterexample remark, $\sum_{m\le X}r(m)^{-1} \le
  (X/q+1)(2+\log q)$, the Cauchy–Schwarz step, the $\sqrt{1+\log X}$
  sharpness fact, and the same-sign diagonal with $m^2 \ge q-1$,
  $\Lambda(m)^2/m \le (\log m)^2/\sqrt{q-1}$ and the
  $\ll (\log q)^2q^{-1/2}$ conclusion (ll. 1498–1541), plus Remark 4.5's
  nonemptiness examples, the $\chi\chi/\chi\bar\chi$ explanation and the
  divisor-count alternative.
- **B.6, the (R2) end-effect accounting** (the other historically lossy
  site): every fact the four deleted parentheticals carried is present as
  positive specification — the matched-window requirement with the
  divergence argument ($K_\infty = L\Phi$, $\int\Phi^2 = 2\pi bL > 0$
  against $\nu \asymp \log(q|\tau|)$, and the $I'\times I'$ degradation),
  the minimum-envelope requirement with $\int\psi \ge 2\lVert\varphi
  \rVert_1 \asymp L$, the linear entry of $\Psi_0$ in both end effects
  with the source's $10\Psi_0^2 + 6c_\varrho\Psi_0/h$ display and the
  $L/\log L$ inflation, the repaired interchange bound
  $|\nu_{X,\chi}| \ll l + \sqrt X + \log(2+|\tau|/T)$ verbatim, and the
  lattice tail $\asymp L^3l^2\Psi_0$ "not exponentially small" with the
  lattice-spacing geometry.

## E. Summary

1. 120 class-(a)/(d) ledger entries verified against the 2.4.3 text: 117
   KEPT, 2 WEAKENED, 1 LOST; 93 class-(b)/(c) entries spot-checked, four
   misclassification findings, none load-bearing.
2. The one LOST fact is the flat-top-limit empirical check ($1.41088$ vs
   $1.41111$; 2–3% over 80,153 instances): its ledgered destination, a
   verification appendix, was never created.
3. The one substantive WEAKENED fact is its sibling — the closed-form
   window-functional agreement $8.9\cdot10^{-16}$ — leaving the article
   with no statement that either closed form was numerically checked.
4. Both losses are the same defect: sample-s4's two "(d) relocated"
   entries pointed at an appendix the full pass never wrote. Everything
   the units relocated *within* the article arrived.
5. The reassembly is lossless: every unit `section.tex` line absent from
   the manuscript is a documented 2.4.3 edit.
6. Keeper map: nineteen of twenty stories single-homed and complete. The
   acyclicity story has two homes (§6 full, §8 recap) because the PROTOCOL
   and the inventory disagreed and both units obeyed their own brief; §8's
   pointer into B.5 is stale as a result.
7. The PROTOCOL's own keeper map contained one error — the 8π → 16π story
   assigned to Appendix C, which never held it. The appC unit caught it
   and did nothing, which was right.
8. Cosmetic residue of a class-(c) deletion: the article prints Tables 1,
   2, 4, 5.
