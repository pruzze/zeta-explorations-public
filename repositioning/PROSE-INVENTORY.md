# Prose-defect inventory — latex/family-theorem.tex (v2.4.1, build 4fe1161)

Input to the 2.4.2 style pass. Style contract: `.claude/skills/math-prose/SKILL.md`
(Rule 1 register/no filler; Rule 2 say it once; Rule 3 uniform level).
Line numbers refer to the file as of this inventory (4578 lines).
Do not edit the manuscript from this file without re-checking line numbers;
under the math freeze, display math / statements / constants are untouchable.

---

## 0. Linter output (`python3 scripts/prose_lint.py latex/family-theorem.tex`), organized

### 0.1 Blocklist hits (7)

| # | pattern | line | context | disposition |
|---|---------|------|---------|-------------|
| 1 | `machinery` | 77 (abstract) | "whose inertia machinery we port" | reword ("whose inertia argument we port") |
| 2 | `machinery` | 2122–2123 (§6) | "through the source paper's §5 machinery, averaging before estimating" | reword ("through the source paper's §5") |
| 3 | `machinery` | 2598 (§8) | "extends the source paper's inertia machinery" | reword |
| 4 | `machinery` | 3078 (B, Purpose) | "certified by (R5) out of the same §5 machinery" | reword |
| 5 | `machinery` | 3673–3674 (B.7) | "carry exactly the weights of the (R5) machinery" | reword ("the weights of step (R5)") |
| 6 | `note that` | 2817 (§10) | "Note that this article's Appendix B is *not* among them" | drop "Note that" |
| 7 | `note that` | 4157 (D.3) | "and note that $L$ cancels in $\Xi_1$" | drop "note that" |

### 0.2 Linter repetition report (n-grams), with locations

| repeated phrase | linter count | locations | keeper |
|---|---|---|---|
| "by two independent blind re-derivations" | x4 | 109, 272, 304, 3406 | §7 (G1) record only — see R1 |
| "an earlier version of this paragraph" | x4 | 279 (=2279), 509, 3532, and cognates (26 "earlier version" + 27 more version-history sites; full list §2.4) | delete all — see C-class |
| "the primary reference here for every imported statement that survives in it" (chain of x3 n-grams) | x3 | 101, 4450, 4495–4496 (bibliography) | Notes on the two primary sources (4450) — see R2 |
| "prints in the second sentence of its Theorem A" | x3 | 293–294, 3989, 4272 | App D intro (3989) — see R21 |
| "the family trace and second moment" | x3 | 683–684, 2746–2747, 2835–2836 | benign (§9/§10 uses are hypothesis statements); keep |
| "the derivation is recorded in the repository" | x3 | 2390–2391, 2515–2516, (2133-area cognate) | keep both closers, shorten one — see R12 |
| "simple and on the critical line" | x3+ | title 44, 2753, 2997, bib 4491 | benign (technical phrase); keep |
| NEARDUP 0.71 (g2g3-verification closers) | 1 pair | 2390–2393 vs 2515–2518 | see R12 |
| NEARDUP 0.71 (AF26 provenance) | 1 pair | 4444–4451 vs 4514–4518 | see R2 |

---

## 1. Repetitions the linter missed

Format: all locations → single keeper. "Delete" means delete the restatement,
leaving at most a `\ref`.

**R1. The gap-closure story (G1–G3 closed 17 Aug 2026; blind re-derivations;
"internal work, not external validation").** Told in EIGHT places:
- 86–89 (abstract, one clause)
- 103–111 (extended summary, "Sources and status")
- 262–276 (status note *inside* the theorem statement)
- 299–321 (post-theorem status paragraph, incl. the (G1)–(G3) enumeration)
- 334–336 and 351–353 (audit subsection, twice within 20 lines)
- 487–489, 500–505 (error-budget paragraph)
- 2264–2360 (§7, the canonical dated record)
- 3398–3411 (B.5) and 2673–2721 (§8 blind protocol)
→ **Keeper: §7 (sec:gaps).** Abstract keeps one clause (86–89). The theorem's
status note shrinks to two sentences (status + pointer to §7). 299–321 deleted
entirely. 347–354 deleted (verbatim duplicate of 332–337, twenty lines above).
B.5's closure recap (3398–3411) becomes one sentence + \ref.

**R2. AF26 / v1 / v2 provenance ("released, human-authored and human-verified
form of the silent August 13 revision; primary reference for every imported
statement that survives").** Told in SIX places:
- 76–81 (abstract), 98–102 (extended summary)
- 802–810 (§2, inside one sentence spanning 9 lines) and 840–847
- 2599–2617 (§8)
- 4444–4457 + 4459–4485 ("Notes on the two primary sources" — the canonical place)
- 4508–4518 and 4520–4528 (bibliography annotations repeating the Notes verbatim)
→ **Keeper: "Notes on the two primary sources" (4442–4485).** Bibliography
entries keep one pointer clause each ("provenance and scope in the Notes"),
not the full formula. Abstract/extended summary keep one clause total; §2 keeps
only the citation-policy sentence (cite AF26 first, pin v1 where absent);
§8 keeps the division-of-labor quote OR the Notes keep it — not both (currently
2600–2603 and 4445–4448 quote the same p.1 statement twice).

**R3. The 8π → 16π off-diagonal constant correction and its derivation
(2π·8 = 16π against avg N ≍ Tl/2π).** Told in FOUR places:
- 446–453 (§1, Table 2 commentary)
- 508–511 (§1, crossover criterion)
- 1811–1826 (lem:offdiag scope note — the actual derivation)
- 2048–2052 (§5, "What that choice does not buy")
→ **Keeper: 1811–1819 (the derivation, minus the version history 1820–1826).**
§1 quotes the number with a \ref; §5 keeps one clause identifying the term.

**R4. The two normalizations of the bridge ("the same inequality written two
ways": raw sums w_q = W(q/Q) vs per-modulus averages w_q = W(q/Q)(q−2) = CIS
convention).** Told TWICE, 30 lines apart:
- 643–653 (proof, "Which representation")
- 686–694 (remark, "Two further disclosures. The first is a matter of representation")
→ **Keeper: the remark (686–694), where a reader looks for positioning; the
proof keeps one sentence fixing the representation it uses.**

**R5. The T-range audit and the common-window variant.** Told TWICE:
- 548–603 (robustness paragraph — the audit itself)
- 702–724 (bridge remark — re-derives the common-window variant in full, incl.
  the (log q)^{A+1} manipulation)
→ **Keeper: 548–603.** The remark's 702–724 compresses to two sentences
(claim + \ref); the "Earlier versions declined to claim… upgraded" narration
(702–707) is deleted outright.

**R6. The acyclicity / dependency-graph story ((R2) out of the cycle via
Lemma F; source-(5.10) → (R5) → lem:offdiag one-directional; "the pair is a
leaf").** Told in FIVE places:
- 2220–2224 ((R5) closing sentences)
- 2226–2251 ("What the decoupling establishes, and what it does not")
- 2417–2426 ((G2), "This item subsumed…")
- 3073–3089 (B, Purpose)
- 3382–3398 (B.5, "Scope and limitation")
→ **Keeper: one paragraph in §6 (merge 2220–2224 with a halved 2226–2251).**
(G2) keeps one sentence; B Purpose keeps two sentences (what Lemma F proves,
from what); B.5's recap deleted.

**R7. The constant b (definition b := L^{-1}∫φ⁴; 2πbL = ∫Φ² retained as a
declared over-estimate by 2π²; "not the source's outer constant").** Told in
THREE places:
- 1719–1755 (pre-lemma "Notation carried in" paragraph)
- 2215–2219 ((R5))
- 2385–2416 ((G2) closure, incl. re-definition of b at 2386–2387)
→ **Keeper: definition once at first use (1737–1744, trimmed); the derivation
in (G2).** The misreading history (1723–1736, "It is not the source's outer
constant, and earlier versions described it as one… which is where the
misreading came from") is deleted; (R5) keeps the weight statement + \ref.

**R8. The l vs ℓ_{1,χ} reconciliation (identity m(λ₁) − m(λ), the numbers
3.7·10⁻³ / 0.217 / factor ≈ 60, H′(1) = 2/3, "read the coefficient at λ₁").**
Told TWICE in full:
- 1679–1692 (lem:diag, Import status — with the display)
- 2486–2500 ((G3)(c) — same identity, same three numbers, same conclusion)
→ **Keeper: lem:diag (the display is frozen there).** (G3)(c) compresses to
two sentences + \ref to the lemma.

**R9. The 1.5038-vs-1.4111 measurement = source's Remark 5.9; the §7.1 minimal
hypothesis list; "the reader loses nothing by taking w = 1".** Told in THREE
places:
- 239–252 (§1 ramp-width paragraph — the convention itself)
- 1692–1716 (lem:diag Import status — source-compliance reading)
- 2546–2556 ((G3), "Two things were not at issue" — third telling)
→ **Keeper: §1 for the convention; Import status for the §7.1 compliance (once,
shortened).** 2541–2563 deleted except its final scope sentence.

**R10. The X < q/2 endgame regime (cases (i)–(iii) empty; the weight hypothesis
comes from (R5)/(5.10), not Lemma F; the redo-needed caveat at X ≥ q).** Told
THREE times within one lemma:
- 1781–1783 (statement), 1786–1810 ("Scope of the uniformity claim"),
  1976–1990 (proof end, "Regime remark (worth stating)")
→ **Keeper: the Scope note (1786–1810, trimmed of its version history).** The
proof-end regime remark (1976–1990) is a near-verbatim duplicate — delete down
to the one clause the proof itself needs ("the division by Tl, not the
counting, consumes T ≥ (log q)^{2+ε}", already at 1973–1976).

**R11. Coprimality is automatic under X < q/2 (prime powers of q exceed X).**
Told THREE times:
- 1639–1641 (lem:diag, the (log q)²/q cost)
- 2448–2461 ((G3)(a) — full re-derivation)
- 3198–3213 (B.3 Step 0 + a 15-line "Contrast" parenthetical re-explaining
  the lem:diag cost and the §7.3 remark)
→ **Keeper: B.3 Step 0 (3198–3201, the two-line argument).** (G3)(a) keeps its
one-sentence conclusion + \ref; the Step-0 contrast parenthetical (3202–3213)
is deleted.

**R12. The paired closers "The derivation is recorded in the repository,
g2-weight-import.md / g3-diagonal-import.md, and was independently re-derived
and re-verified against the pinned source in g2g3-verification.md."**
- 2390–2393 ((G2)) and 2515–2518 ((G3)) — linter NEARDUP 0.71.
→ **Keep one full sentence at (G2); (G3) closes with "recorded and re-verified
as for (G2)" + file name.**

**R13. B.7 supersedes repository Lemma 4.5 ("carried as a two-line pointer
while its inlining was a declared writing task through Version 2.2").** Told
TWICE:
- 2140–2149 ((R1)) and 3595–3599 (B.7 header)
→ **Keeper: B.7, one sentence, without the version history.** (R1) keeps only
the \ref to B.7.

**R14. The per-character → averaged transfer repair (quantifier error found by
external adversarial review, 23 Aug 2026, openai-critique-v241.md).** Told
TWICE:
- 1122–1129 (lem:ranktrace Step 4) and 3490–3494 (B.6)
→ Both are version narration; if credit is retained at all it belongs in §8 in
one clause. Delete both parentheticals.

**R15. The (G1) scale-mixing supersession (iint-scale vs trace-scale; "Ll/T
divided the wrong normaliser").** Told THREE times:
- 2325–2341 ((G1) record), 3508–3518 (B.6 density parenthetical), 3571–3577
  (B.6 closing parenthetical)
→ **Keeper: (G1) record, halved.** Both B.6 parentheticals deleted (B.6 now
simply states the one-scale accounting it uses).

**R16. "First in the cell / no record claim in either neighbor."** Told FOUR
times: 89–93 (abstract), 138–143 (extended summary), 726–738 (bridge remark),
847–858 (§2).
→ **Keeper: §2 (with the literature-search citation) + one clause in the
abstract.** Extended-summary and remark versions compress to \ref.

**R17. Hua–Yang comparison.** 143–147 (extended summary parenthesis) duplicates
the dedicated note 890–926 (§2).
→ **Keeper: §2 note.** Extended summary keeps a half-sentence + \ref.

**R18. Lemma F's ingredient list ("full orthogonality mod a prime,
Σ Λ(n)/n ≤ log x + 2, Minkowski, Stirling").** Told TWICE: 3178–3195 (post-
statement paragraph) and 4341–4344 (Table 5 row, abbreviated — acceptable as a
table entry). The post-statement paragraph also self-corrects in print
(3191–3195); delete the parenthetical, keep the list once.

**R19. B ≈ l + 4√X is "a fatal power of q" per character.** Told THREE times:
2154–2157 ((R2)), 3116–3117 (B.1), 3498–3499 (B.6).
→ **Keeper: (R2).** The other two compress to "per character B is a power of q".

**R20. The Ψ₀ envelope story (minimum-not-split; the |r| ≤ 1 split would
inflate by L/log L).** 3441–3479 (B.6) tells it once as mathematics and once
more as version history ("An earlier version of this appendix split at
|r| = 1…", 3463–3477). Keep the mathematics; delete the counterfactual
narrative, keeping the one-line warning that the minimum is required.

**R21. "The constants AF26 prints in the second sentence of its Theorem A."**
Told THREE times: 293–294 (§1 variant note), 3989–3990 (App D intro), 4271–4272
(theoremMT status note).
→ **Keeper: App D intro.** The other two say "the AF26 Theorem A constants"
with \ref.

---

## 2. Chatty / non-mathematical passages

Quoted by first line; range; class (M = metaphor/register, N = process
narration, V = version history, E = enthusiasm/meta-commentary).

### 2.1 Front matter and §1
| # | first line (quote) | lines | class |
|---|---|---|---|
| C1 | "The window is infrastructure, not the idea:" | 118–121 | M |
| C2 | "\emph{Note for readers of earlier versions.} Through Version~2.2 the" | 179–182 | V |
| C3 | "\emph{The ramp-width convention is load-bearing.}" | 234–260 | M/N ("load-bearing"; "the convention one arrives at by reading w off a numerical implementation") |
| C4 | "The status note replaces an earlier asterisk convention." | 299–321 | V (ends "An earlier version of this note stated (G3) as… wrong on both counts") |
| C5 | "A reviewer proposed renaming this quantity $q_{\mathrm{audit}}$…" (footnote) | 338–345 | N |
| C6 | "(an earlier version printed ``$D_0/T < 0.14$ always'' here… finding m-4 of the v19 read)" | 417–420 | V |
| C7 | "a threshold rounded down is a threshold this article does not have. (Earlier versions quoted…)" | 441–446 | V/M (aphorism) |
| C8 | "A second, smaller correction is of the same kind:" … "a budget that charges one error at two different rates is not an audit" | 455–467 | V/M |
| C9 | "The square is a sufficient condition… and earlier versions of this paragraph quoted it for both." | 478–481 | V |
| C10 | "…earlier versions omitted that term from the budget altogether." / "an earlier version of this paragraph dropped the factor $2/3$" | 503–505, 508–517 | V |
| C11 | "not a value attained at any modulus a reader is likely to have in mind" | 540–543 | M |
| C12 | "an earlier version quoted $10^{81900}$, rounded down against the stated rule" (and the 10^{10^{29}} twin) | 534–540 | V |
| C13 | "(earlier versions printed $T \asymp …$ there against a \S1 that fixes $T$ with $:=$ --- an overclaim until this audit, recorded as finding I10…)" | 563–566 | V/N |
| C14 | "Earlier versions declined to claim window-alignment… the disclaimer is upgraded to exactly the following." | 702–707 | V/N |

### 2.2 §2–§5
| # | first line | lines | class |
|---|---|---|---|
| C15 | "(Through Version~2.2 the title and running text used ``low-lying''… renamed on 18~August 2026…)" | 796–800 | V |
| C16 | "The remark's own provenance is documented from the source side…" (companion-volume narrative, "whose entire recorded yield was 'a hedged remark and one line of records'") | 823–847 | N |
| C17 | "The full text was obtained and read on 19~August 2026… an earlier version of this note could source only the abstract" | 869–874 | N/V |
| C18 | "(added 19 August 2026, the day the full text was read; the paper was posted 17 August)" | 890–891 | N |
| C19 | "The imported inequality of Step 1 has independent human corroboration:" (unsigned informal note, 5 pp., provenance details) | 980–990 | N (inside a proof) |
| C20 | "(Versions through 2.4 asserted the transfer per character… found by an external adversarial review, 23 August 2026…)" | 1122–1129 | V |
| C21 | "The polynomial factor is $D_0 \asymp l^2$, not the $\sqrt{D_0} \asymp l$ recorded in the outline of earlier drafts" (footnote) | 1322–1328 | V |
| C22 | "Two things are absorbed in the last display…" ending "Readers who want a clean power of $q$ below $\e^{\e^9}$ should use that form" | 1389–1412 | E (reader-directed advice; keep condition A7 content, cut the essay) |
| C23 | "\emph{Import status.} The transfer… is \emph{not} an unwritten citation, as earlier versions of this article asserted" | 1654–1678 | V |
| C24 | "which an earlier version of this article offered as evidence that the import hides a convention" + the 80,153-instance numerics | 1701–1716 | V/N |
| C25 | "\emph{It is not the source's outer constant, and earlier versions of this article described it as one.}" … "which is where the misreading came from" … "precisely the class of defect item (G2) existed to catch" | 1723–1736 | V/N |
| C26 | "(An earlier version declared the $mn \equiv \pm 1$ class with the opposite-sign weight; corrected after a numerical stress test…)" | 1786–1789 | V |
| C27 | "(Versions through 1.9 printed the constant as $8\pi$, which matched neither…)" + "stress-tested numerically with zero violations across $q \le 10^7$" | 1820–1830 | V/N |
| C28 | "(Earlier versions multiplied the two prime sums and omitted the weight…)" | 1853–1858 | V |
| C29 | "the formalization found the $T$-cap split of an earlier draft unnecessary; an earlier half-offset parametrization… is retired" (footnote) | 1876–1878 | V |
| C30 | "contrary to an earlier version of this proof, case (i)'s counting does NOT apply verbatim" | 1893–1897 | V |
| C31 | "(an earlier reading could take the displayed $\ll L$ as the factor…)" | 1906–1908 | E |
| C32 | "(Earlier versions quoted $O(\log q)$ here, and were wrong in both directions at once:…)" | 1947–1954 | V |
| C33 | "(That $o(1)$ is the divisor bound's… Earlier versions wrote both as $\varepsilon$.)" | 1963–1966 | V |
| C34 | "Regime remark (worth stating):" | 1976–1978 | E (also R10 duplicate) |
| C35 | "\emph{What that choice does \emph{not} buy.} An earlier version of this paragraph justified the $o(1)$ by asserting… That is false as a justification" | 2039–2054 | V |

### 2.3 §6–§11
| # | first line | lines | class |
|---|---|---|---|
| C36 | "…superseding Lemma~4.5 of the repository draft… a declared writing task (through Version~2.2). It is deliberately \emph{not} listed among (G1)--(G3)" | 2140–2149 | V/N |
| C37 | "The $-1$ classes are real: at $q = 43$… the measured parity-resolved averaged prime density (rms $0.0908/0.0906$…) confirms the $128$-term." | 2150–2152 | N (numerics narration) |
| C38 | "Earlier versions of this step asserted acyclicity without recording… described the surviving pair as a two-node cycle of open well-foundedness" | 2245–2251 | V |
| C39 | "(…an earlier version of this paragraph mis-attributed that phrase to B.6…)" | 2277–2281 | V |
| C40 | "It has now been verified, by design redundantly. The source's proof was re-run line by line… by two independent solvers working from an identical frozen brief, sealed from each other's output" | 2285–2295 | N (protocol narration inside §7; the protocol's home is §8) |
| C41 | "The incompatibility of those two printed accountings was the outstanding CRITICAL finding of the last full read" | 2337–2341 | N/V |
| C42 | "An earlier form of the closure note asserted a composite-$q$ rate… and is withdrawn." | 2537–2539 | V |
| C43 | "Two things were \emph{not} at issue in this item, and earlier versions of this section wrongly said they were." | 2541–2563 | V |
| C44 | "\emph{Comparison with the source campaign's review process.}" (three blind hostile AI referees… credence $\approx 0.4$) | 2645–2671 | N |
| C45 | "\emph{The blind protocol, for the one item that needed it.}" ("Opus, 15~August, 1150 lines; Fable, 17~August, 847 lines"; "The strengths proved complementary rather than redundant") | 2673–2721 | N (keep the protocol in 5 sentences; the connoisseurship of the two solvers is not mathematics) |
| C46 | "An earlier version of the sentence below named Section~6 as the zero side; that was a scope violation and a misattribution" | 2843–2845 | V |
| C47 | "One honesty point uncovered in review:" | 2871–2875 | N (keep the point, cut the framing) |
| C48 | "Lemma D and the four-wall map" (section title) + "(The repository ledger and the companion note write these as R1--R4; the relabelling is this article's…)" | 2884, 2911–2922 | M (coined nickname) / N |
| C49 | "(Earlier versions printed the condition as ``$\lambda \ge 5/2$'', an inversion of the same arithmetic…)" | 2933–2937 | V |
| C50 | "Three further measurements support the program's inputs:" … "the $q = 503, 701$ points were predicted before their zero data existed" … "the truth is exactly what the certificate wants; only the provability is open" | 2941–2961 | E/N (numerics narration + enthusiasm) |
| C51 | "The map bottoms out in a single classical statement." / "Its truth has enormous margin" | 2963, 2979–2980 | M/E |
| C52 | "(sufficiency only; the necessity claim of an earlier version was an artifact of the absolute-value assembly)" | 2967–2969 | V |

### 2.4 Appendices
| # | first line | lines | class |
|---|---|---|---|
| C53 | "(An earlier version printed the maximum as $(3k)^k\e^{-k}$; that is not the maximum…)" | 3019–3031 | V (13-line parenthesis; the Lean cross-check sentence can survive in one line) |
| C54 | "Measured: $\e^{2.85 - 1.444\sqrt\beta}$ ($R^2 = 0.995$) — the rigorous $2/3$ is conservative by a factor $\approx 2.2$" (and its twin at 1186–1187) | 3049–3051, 1186–1187 | N (numerics narration; keep once at most) |
| C55 | "In the earlier drafting that bound was justified through… a possible logical cycle" | 3073–3089 | V/N (also R6) |
| C56 | "Two points of reading, recorded because they were flagged in review." | 3103–3117 | N (defensive exposition) |
| C57 | "An earlier version printed here ``No lemma of \S4 or \S6 is used,'' contradicted two paragraphs later…" | 3188–3195 | V |
| C58 | "\emph{This inequality is the crux of the freestanding character of the lemma.}" | 3284–3294 | E (keep the counterfactual mechanism in 2 sentences, cut the drum-roll) |
| C59 | "(…earlier versions quoted $1.5099$, which rounds an upper bound in the optimistic direction.)" | 3339–3347 | V |
| C60 | "…and the honest limitation" / "Two further honesty points." | 3349, 3382–3383 | M (register) |
| C61 | "(Kernel corrected: an earlier draft wrote $(K_\infty - K_d)^2$ here, which is wrong algebra. Region corrected: an earlier version wrote…)" | 3429–3441 | V (keep the matched-window requirement, cut the corrections log) |
| C62 | "The distinction is not cosmetic. An earlier version of this appendix split at $|r| = 1$…" (incl. inner "an earlier version said ``quadratically in $\mathcal E_1$''") | 3463–3477 | V |
| C63 | "(Through version 2.4 this parenthetical asserted the constant bound… caught by an external adversarial review, 23 August 2026…)" | 3490–3494 | V |
| C64 | "(The density here is $l$… earlier versions printed this accounting in $\ell$… Nothing moves…)" | 3513–3518 | V |
| C65 | "(An earlier version of this paragraph claimed the lattice-tail piece was… geometrically false… and the claim is withdrawn.)" | 3532–3537 | V |
| C66 | "(Earlier versions printed here the ratio $Ll/T$…)" + "\emph{Retired justification.}" | 3571–3583 | V |
| C67 | "\emph{Status: derived and independently recomputed (review record in the repository) — every constant below…}" | 3825–3831 | N (compress to "independently recomputed; repository chls-resolution.md") |
| C68 | "\emph{This is the structural point of the whole appendix.}" | 4103–4109 | E (state the fact; cut the fanfare) |
| C69 | "What is \emph{not} invisible, and is the entire point, is the permanent gap" | 4242–4244 | E |
| C70 | "This is the one place where the variant is \emph{cheaper} rather than dearer." | 4421–4422 | M |

**Version-history parentheticals, global count: 53 sites** (grep
`earlier version|versions through|through Version|earlier draft|earlier form|
earlier reading|earlier half|v19 read`): lines 179, 299, 316, 417, 444, 447,
504, 509–510, 535, 539, 563, 702, 796, 871, 1122, 1323, 1655, 1702, 1786,
1820, 1853, 1876–1877, 1894, 1906, 1947, 1966, 2039, 2146, 2233, 2245, 2279,
2417, 2420, 2537, 2560, 2843, 2934, 2968, 3019, 3075, 3191, 3346, 3429, 3431,
3463, 3471, 3490, 3515, 3532, 3572, 3599. **Default disposition: delete.**
The repository (WORKLOG, referee-notes.md) is the changelog; the article is
not. Exception: where a correction changed a *printed number* that an external
reader may have quoted (the 8π→16π constant, the 10^{914}→10^{3357} threshold),
ONE erratum-style sentence per number may survive, in §1's audit, without the
forensic re-enactment.

---

## 3. Uneven-level passages (Rule 3)

| # | lines | content | verdict |
|---|---|---|---|
| U1 | 1602–1620 | Proof of Lemma 4.3 (character sums): full orthogonality of the character group, principal-character subtraction, parity split — textbook material | **COMPRESS-TO-CITATION**: one sentence ("standard orthogonality; removing χ₀ costs the O(1/q), which belongs to the parity-resolved forms alone") + keep the Lean footnotes |
| U2 | 992–1035 | Step 1 of lem:ranktrace re-proves the source's matrix inequality (Lemma 3.2/(3.1) of AF26) in full, general c | **COMPRESS-TO-CITATION**: cite AF26 (3.1) at c = 2 (proof level per standing rule); keep only the two sentences the port needs (non-scale-invariance; sharpness at multiplicities 1, 2). If the general-c display must stay for the distinct-zero variant, keep the display, cut the proof to "split Q = Q₊ − Q₋ and apply von Neumann; [paper, Lemma 3.2]" |
| U3 | 943–954 | Bombieri attribution paragraph quoting BOTH source versions verbatim | **COMPRESS-TO-CITATION**: one sentence citing Bom00 + AF26 §3; the two verbatim quotes go |
| U4 | 1160–1188 | Proof outline of lem:gevrey — the Gevrey-2 integration-by-parts optimization is standard; the constants are the content | **COMPRESS**: keep the constant chain (it is App A's summary), cut the pedagogy ("Gevrey-2 optimization" gloss, the measured-decay aside 1186–1187) |
| U5 | 1438–1445 | "φ is C² — in fact C^∞, being Gevrey-2; C²_c is all the explicit formula asks for" — explains what Weil's explicit formula needs | **COMPRESS** to the citation already present |
| U6 | 655–673 | Bridge proof, unweighted form: the split at √Q written out at term-count level (standard positivity/summation argument) | **COMPRESS** to three lines |
| U7 | 3103–3117 | B.1 "Two points of reading": ν is a function not a measure; the cutoff is exact | **DELETE** (a professional reads both off the definitions; if a reviewer stumbled, the definition — not a commentary — is the fix) |
| U8 | 3198–3213 | B.3 Step 0 + Contrast parenthetical (see R11) | Step 0: keep 2 lines. Parenthetical: **DELETE** |
| U9 | 3229–3248 | B.3 Step 2: "a multiple of q of absolute value < q is 0", parity-class emptiness | **COMPRESS** lightly (the X < q/2 pivot sentence stays; the arithmetic narration shrinks) |
| U10 | 3250–3263 | B.3 Step 3: Rosser–Schoenfeld/Mertens bookkeeping written out | **COMPRESS-TO-CITATION**: state the two bounds with [RS62, Thm 6]; the prime-power-tail arithmetic goes to a half-sentence |
| U11 | 3277–3296 | B.3 Step 5: (Re S)² ≤ |S|² plus the counterfactual exact expansion | **COMPRESS**: the inequality + one sentence on what the counterfactual would re-import (this is the load-bearing acyclicity fact); cut C58's framing |
| U12 | 3855–3928 | App C Steps 1–3: Gallagher smoothing, Gauss-sum reduction, sharp additive sieve — all classical (the appendix itself says so, 3935–3941) | **KEEP the chain but COMPRESS the exposition**: the purpose is the explicit 16, so displays stay; the surrounding tutorial clauses ("This is a finite sum of indicator functions", "identity-then-inequality") go. Remarks (i)–(iv) keep (iv) (the necessity of N−1) and halve (i)–(iii) |
| U13 | 4032–4076 | D.1 (i)–(v): verifications that a product of nonincreasing functions is nonincreasing, C^∞ via infinite-order vanishing, etc. | **COMPRESS**: the five hypotheses in one display-less paragraph; keep the two computed constants (‖φ″‖₁ ≤ 13.1, 32.6) |
| U14 | 2150–2152 | (R1): empirical confirmation of the −1 classes (rms measurement) | **DELETE** (numerics narration; the classes are proved present, no measurement needed) |
| U15 | 2941–2961 | §11: three supporting measurements (Fejér statistic, amplitude-ratio decomposition, Montgomery–Soundararajan fit) | **COMPRESS** to two sentences + repository pointer: the section's mathematical content is the wall map and (◊◊), not the instrument log |
| U16 | 4424–4440 | D.8 numerical verification: full log of what was checked to how many digits | **COMPRESS** to one sentence + repository pointer (the per-check inventory is repository material) |

---

## 4. Count summary per section

Defect sites (a multi-location repetition counts once per location it touches
in that section). R = repetition site, C = chatty/narration passage,
V⊂C = version-history parenthetical, U = uneven-level passage.

| section | lines | R | C (of which V) | U | total | worst offenders |
|---|---|---|---|---|---|---|
| Front matter (abstract + ext. summary) | 1–188 | 6 | 2 (1) | 0 | 8 | R1, R2, R16, R17; C1, C2 |
| §1 Setup and statement | 189–740 | 10 | 14 (11) | 1 | 25 | **worst section**: status notes ×2, audit narration C5–C14, R3/R4/R5 doublets |
| §2 Relation to prior work | 741–927 | 2 | 4 (2) | 0 | 6 | C16 companion-volume narrative |
| §3 The zero side | 928–1414 | 1 | 4 (3) | 4 | 9 | U2 (re-proved import), C22 |
| §4 Averaged trace and second moment | 1415–1992 | 7 | 13 (11) | 1 | 21 | **second worst**: Import-status essay 1654–1716, scope/regime duplication R10, version parentheticals C26–C33 |
| §5 Assembly and the endgame | 1993–2114 | 1 | 1 (1) | 0 | 2 | C35 |
| §6 The reduction through §5 | 2115–2263 | 3 | 3 (2) | 1 | 7 | R6 double-telling, C36–C38 |
| §7 Declared gaps and closure | 2264–2587 | 7 | 8 (6) | 0 | 15 | **third worst**: R7/R8/R9/R11/R12/R15 re-tellings, C39–C43 |
| §8 AI methodology and provenance | 2588–2722 | 2 | 2 (0) | 0 | 4 | C44, C45 (protocol connoisseurship) |
| §9 Part II outlook | 2723–2760 | 0 | 0 | 0 | 0 | clean |
| §10 Strip-conditional theorem | 2761–2883 | 0 | 2 (1) | 0 | 2 | C46, C47; blocklist #6 |
| §11 Lemma D and the four-wall map | 2884–3001 | 0 | 5 (2) | 1 | 6 | C48 nickname, C50 measurement narrative |
| App A Gevrey constants | 3002–3069 | 0 | 2 (1) | 0 | 2 | C53 |
| App B decoupling (F, B.1–B.7) | 3070–3811 | 9 | 12 (10) | 5 | 26 | **worst appendix**: version-correction log C55–C66, U7–U11 |
| App C hybrid large sieve | 3812–3974 | 0 | 1 (0) | 1 | 2 | C67; U12 mild |
| App D Montgomery–Taylor | 3975–4441 | 1 | 4 (0) | 2 | 7 | C68–C70; U13, U16 |
| Notes on sources + bibliography | 4442–4578 | 2 | 0 | 0 | 2 | R2 bibliography duplicates |
| **Totals** | | **51** | **77 (51)** | **16** | **144** | |

Priority order for the 2.4.2 pass, by density and reader impact:
**§1 → App B → §4 → §7 → front matter → §8/§11**, then the singleton
parentheticals everywhere. Estimated prose reduction if every disposition above
is applied: roughly 20–25% of the running text, with zero display math touched
(verify with `scripts/math_freeze_check.py` after each batch, and re-run
`scripts/prose_lint.py` to zero blocklist hits).
