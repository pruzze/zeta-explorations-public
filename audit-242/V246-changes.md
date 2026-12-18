# Version 2.4.6 — the presentation edition: what changed and the deleted-fact ledger

**Scope** (Fredrik, 5 Sep evening): everything the naive ChatGPT review
of 2.4.5 and our own moderator read asked for, except the Part I/II
split; plus the verified sharpening of Lemma 4.4 integrated (Fredrik's
"ja, jag följer ditt råd"). Baseline: 2.4.5 (f706d4f). Math freeze:
every display, statement and constant byte-identical except the
changes listed under "mathematics" below; all of those are verified
(audit-242/PHASE2-involution-verdict.md; the recomputation scripts in
audit-242/scripts with the new A8 term).

## Mathematics (the sharpening)

- Lemma 4.4: the bound is now $4\pi bL(L+2)$, uniformly in $T \ge 1$,
  proved by the involution argument (each $m$ has at most one same-sign
  partner across both signs; AM–GM); the fiber-count route of 2.4.5 is
  Remark 4.5(iii) with the note that it is the route formalized in Lean.
- Condition A8: $8\pi^2\lambda(\lambda l+2)/T + 4D_0/T + 4l/T +
  4q^{-1/2} < H(\lambda(q))$. A8 binds nowhere: roots $10^{15.10}$,
  $10^{7.42}$, $10^{4.66}$ at $\varepsilon_0 = 0.5, 1, 2$.
- Table 2: A7 binds at every $\varepsilon_0$; $q_0(0.5) = 10^{362}$
  ($10^{361.32}$; was $10^{3357}$), $q_0(1) = 10^{170}$, $q_0(2) =
  10^{78}$ unchanged; Corollary 1.2's unweighted thresholds $10^{723}$,
  $10^{339}$, $10^{155}$.
- The explicit error display: $(2/3 - H(\lambda(q))) +
  8\pi^2\lambda(\lambda l+2)/T + 4D_0/T + O((\log q)^{-1-\varepsilon_0})$;
  the off-diagonal term exceeds $(2/3)/\log\log q$ until $10^{19.53}$
  ($\varepsilon_0 = 0.5$) and $10^{6.18}$ ($\varepsilon_0 = 1$), never at
  $\varepsilon_0 = 2$; it exceeds the buffer until $10^{45.01}$,
  $10^{35.18}$, $10^{22.18}$; the buffer is below $(2/3)/\log\log q$
  throughout. The $\varepsilon_0 = 0$ aside rewritten (the off-diagonal
  term is no longer constant there; the buffer is).
- D.7: the variant's A7 roots $10^{362.17}$, $10^{169.88}$, $10^{77.35}$
  (the $\varepsilon_0 = 0.5$ quoted threshold becomes $10^{363}$); the A8
  paragraph rewritten (A8 binds nowhere, the variant changes no
  threshold).
- Section 5's "rate of the $o(1)$": the buffer charge $4D_0/T$ is now
  the slowest-decaying explicit error; the off-diagonal and trace
  errors are both $\asymp (\log q)^{-1-\varepsilon_0}$.
- Remark 4.5(iii) records the replacement of the $(\log qX)^3$ bound
  and the move of $q_0(0.5)$ (the "Version 2.4.6" line first placed in
  Section 2 was removed after the referee round: a changelog under
  "Relation to prior work").
- **The explicit error display of Section 1 (referee round, R2 S5-2):**
  its remainder $O((\log q)^{-1-\varepsilon_0})$ of 2.4.5 omitted the
  taper terms of order $1/L$ — the normalisation factors
  $a, b = 1 - O(1/L)$ and Lemma 4.3's reconciliation
  $m(\lambda_1) - m(\lambda) = \frac{2\log 2 - 1}{L}(1 - \lambda\lambda_1/3)$
  — which Section 5's own rate paragraph lists as decaying more slowly
  than the buffer charge for $\varepsilon_0 > 1$. The remainder is now
  $O(1/\log q)$, with the sentence after the display naming the terms;
  Proposition 5.1 carries them as item (h) and concludes
  $o(1) = O((\log q)^{-\varepsilon_0}) + O(1/\log q)$. Theorem 1.1
  ($2/3 - O(1/\log\log q)$), condition A8, Table 2 and the crossover
  moduli are unaffected. A weakening, not a repair of a false theorem;
  the 2.4.5 display was over-precise.
- Proposition 5.1 (new in 2.4.6) corrected after the referee round:
  (b) says "off-diagonal classes, $m \ne n$"; (d) states the
  per-character bound $N_\chi(I' \setminus I) \ll D_0 l$ and the
  family-average identity $2\avg_\chi N_\chi(I') = 2(1+2D_0/T)\avg N(1+O(1/l))$
  in place of a false "i.e."; (c) carries $(1+o(1))$; (g)'s proof is the
  Taylor expansion; the variant sentence of Section 5 says what changes
  in (g) under the Montgomery--Taylor window.
- Proposition 7.1 (new in 2.4.6) corrected: the transcription fact,
  the source-envelope mass and the "two powers to spare" left the
  statement for the proof outline, which now points at Appendix B.6
  as the derivation (B.6's two back-pointers to Section 7 re-pointed);
  the repository-file footnote moved to the closing note.
- Lean claims corrected for the sharpening: the abstract ("finite and
  combinatorial components of the proof"), the Step-3 footnote of
  Lemma 4.2, the Section 5 footnote, and A.5 (the involution and the
  AM--GM step are not formalized; the class lower bound is
  `HeightAxis.w1_minus_lower`).

## Structure

- Propositions: Table 3 → Proposition 5.1 (uniformity at $\lambda(q)$,
  items (a)–(g), with proof); (G1) → Proposition 7.1 (the majorant
  matching; proof outline with the transcription fact and the
  three conditions; the blind-protocol derivation cited); (G2) →
  Proposition 7.2 (the weights of step (R5), with the derivation as its
  proof); (G3) → Proposition 7.3 (uniformity of the diagonal transfer,
  parts (a)–(c) as its proof). Section 7 retitled "Uniform analytic
  transfers". Every "(G1)/(G2)/(G3)" reference in the text now names
  the proposition.
- Appendix E "Admissibility conditions and thresholds": the
  admissibility audit (Table 1, the numerics, Table 2, the threshold
  paragraphs, the constant at accessible $q$, the $T$-range audit) moved
  out of §1 byte-identically; §1 keeps the theorem, the status
  paragraph, the variant, a five-line admissibility paragraph, the
  explicit error display, Corollary 1.2 and Remark 1.3. Appendix D's
  table is now Table 3.
- Front matter: new abstract (≈ 200 words: setting, result, method,
  window, relation to Alpöge–Furman and Hua–Yang, provenance, Lean); an
  unnumbered Introduction in place of the extended summary (result and
  constants; method; the two neighbouring classes and Hua–Yang; Part II
  in one paragraph; provenance and roadmap in one); the title-page note
  reduced to ORCID/email and a two-sentence provenance line; running
  head "Dirichlet zeros at polylogarithmic height"; the version stamp
  on the title page without the build id.
- Section 8 compressed to three paragraphs (division of labour and the
  upstream Lean; the adversarial internal control, the blind protocol
  in three sentences, the final audit, the external status; the
  dependency structure).
- A closing "Code, data and provenance" note (version, build id, Zenodo
  concept DOI, what the repository snapshot holds, the third-party PDF
  policy) before the source notes; the source notes reduced to the
  technical facts (AF26's scope and its two uncorrected printed
  statements; the four preprint-only items; the renumbering table
  kept); the two primary bibliography entries reduced to bibliographic
  data.
- Notation: the B.6 envelope constant is $C_2 := \|(\varphi^2)''\|_1$
  (the source's $c_\varrho$); $\ell := \log q$ written out; $c_\varrho$
  is the Gevrey exponent only.

## Deleted-fact ledger (coordinator's units; the agents' units carry their own NOTES.md)

- (c) Extended summary, "Constants" paragraph: the kernel-class caveat
  on the source preprint's 67.25% ("not pursued and not checked here")
  — history of the preprint; AF26 prints the Montgomery–Taylor
  constants with a Lean certificate, and Appendix D derives them.
- (c) "Sources and status" paragraph of the extended summary: the
  three import obligations "derived and independently re-verified ...
  with dated closure notes" — process; the mathematics is
  Propositions 7.1–7.3.
- (a) "The window" paragraph: the three properties and "Appendix A
  exhibits one" — kept in the Introduction ("its only role is to supply
  that decay with explicit constants"); the comparison "the source
  fixes its ramp in $C^3$" — kept in Lemma 4.3's proof (the source's
  minimal hypothesis list) and Appendix D.1.
- (c) The Status paragraph's dates and "closed by two independent
  blind re-derivations with a blind adjudication" — process; the blind
  protocol is stated in §8 in three sentences.
- (c) §8: the comparison with the source campaign's review process
  (pp. 4, 10–12 of the Anthropic account), the credence-0.4 sentence,
  the "load-bearing steps being inlined" sentence, the blind-protocol
  narrative (dates, line counts, model names, who caught what), the
  "n = 1"/correlated-evidence caveat — kept in one sentence; the
  repository file list — moved to the closing note in summary form. The
  bound the two solvers reached is Proposition 7.1's display.
- (c) The source notes: "silent August 13 revision (v2)", "byte-identical",
  "repository copy", the sha256 lock, "still served at its original
  Anthropic CDN URL" — version control; the URL of the preprint kept in
  its bibliography entry.
- (d) The (G1)–(G3) content: retained in full as Propositions 7.1–7.3
  and their proofs; the "three qualifications" and "two restrictions"
  paragraphs retained verbatim as prose after the proofs.
- (d) Table 3's rows: retained as Proposition 5.1(a)–(g) and its proof,
  with the buffer return added as (d).

## The sentence-level prose pass (5–6 Sep, seven units A–G)

Protocol: the math-prose skill with all amendments, the calibrated
August protocol (repositioning/fullpass/PROTOCOL.md), and the 2.4.6
rule: at most about 25 words per sentence on average, one function per
sentence, no em-dash chains, mathematics-carrying parentheticals become
sentences, every deletion of mathematical content through the
deleted-fact ledger. Units and agents (Opus): A = Introduction, §1, §2;
B = §5–§7; C = §4; D = §3; E = §8–§10; F = Appendices A–B;
G = Appendices C–E. Each unit: freeze PASS against its extract, lint
zero blocklist hits, scope-word diff, ledger in
`prose246/NOTES-<unit>.md`.

| scope | 2.4.5 | 2.4.6 structure | 2.4.6 final |
|---|---|---|---|
| whole document, words/sentence | 27.7 | 26.7 | 16.8 |
| whole document, em dashes (per 1000 words) | 193 (9.8) | 167 (8.7) | 7 (0.4) |
| main text, words/sentence | 33.1 | 30.2 | 17.0 |
| main text, em dashes | 115 | 82 | 0 |
| appendices and notes, words/sentence | 21.5 | 23.1 | 16.6 |
| appendices and notes, em dashes | 78 | 85 | 7 |
| prose words (frozen blocks excluded) | 19783 | 19141 | 18883 |

(Final column measured after the referee round. Metrics: display math and statement environments stripped, inline math
counted as one word, sentences split at ". " boundaries; the seven
surviving em dashes sit inside frozen blocks — Proposition 7.1's
statement, Lemma F(iii), Theorem 1.1-MT, Tables 1 and 3 — and are
queued as sanctioned edits.) The word count did not fall: this was a
splitting pass, and Appendices B–D are proof appendices where every
clause is mathematics.

Defects the agents found and did not silently fix (all in the NOTES):
Appendix E's justification of "A5 never binds" covered only the
$X \ge 2$ half (the size half's root $10^{13.98}$ at $\varepsilon_0 = 2$
lies above the A1–A4 threshold $10^4$; the true reason is A7's
$10^{78}$) — coordinator's edit: "Both roots lie below the A7
thresholds of Table 2, so A5 never binds"; Appendix D.1 uses $\chi$ for
both the source's cutoff and a Dirichlet character (left byte-identical;
sanctioned-edit candidate); the 271-word "sentence" of Appendix E is
Table 1 itself (frozen). Three near-misses were caught by the agents'
own mechanical checks and reverted before delivery: a dropped "exactly"
(§3), a dropped subject $\mathcal E_1$ and a dropped "no" (Appendix B.6).

Coordinator's edits outside the units: the closing note "Code, data and
provenance" split into three sentences; the review package's stamp and
its 2.4.6 scope note.

## Tooling: the freeze script was vacuous for statements (found 5 Sep, fixed)

`scripts/math_freeze_check.py` extracted environments with
`re.findall` over a pattern containing a capturing group, which returns
the group (the environment name), not the match; only the `\[...\]`
displays were ever compared. Demonstrated with a mutated Lemma 3.2
statement (old script: PASS; corrected script: FAIL). Corrected to
`finditer`/`group(0)`, and `tabular`, `theoremMT`, `lemmaF`, `thmHLS`
added to the frozen classes. Re-verification under the corrected
script: units A–G each PASS against their extracts; the assembled
2.4.6 PASSES against the structure state (114 blocks); the diff against
2.4.5 is exactly the sanctioned list above. Retroactive check of the
2.4.2 style pass (393cae3 → 0c54cc6): two frozen blocks changed,
both vocabulary-only (Theorem 1.1-MT: "endgame term is" → "coefficient
of the $1/\log\log q$ term is"; the Table-3 tabular: "endgame
choice/regime" replaced, Lean identifiers and "(G1) closure" removed) —
no mathematical change; the 2.4.3–2.4.5 statement changes were all
sanctioned edits.

## Referee round on the assembled 2.4.6 (6 Sep; `prose246/REFEREE-R1/R2/R3.md`, `REFEREE-ADJUDICATION.md`)

Three hostile Fable readers (invariance against 2.4.5 by word-level
diff, plus the terse style referee): FATAL 0, SERIOUS 16, MINOR 83,
TASTE 71. Role-1 verdict: the prose pass changed no mathematics;
the SERIOUS items were stale descriptions of Lemma 4.4 after the
sharpening, defects in the text written for 2.4.6 (Propositions 5.1
and 7.1, one dangling "the table"), five unledgered deletions (all
restored: the fixed-modulus height requirements of Bauer/Wu and the
disjointness line in the Introduction; "checked numerically to
$q = 10^6$"; the two source-notes facts separating the preprint's
Remark 7.2 from AF26 v2's; the deposit-date sentence), and three
pre-existing referee-level exposures (Appendix E's completeness claim,
now "extends ... provided T enters only through the three gates";
the repository-proved statements of Sections 9--10, wording
downgraded, design deferred). Executed: all SERIOUS, 78 of 83 MINOR,
about 50 of 71 TASTE; the rest deferred with reasons in the
adjudication file.

Deleted-fact ledger, coordinator's referee-round edits: (c) the
Introduction's "comparison table ... removed" paragraph (version
control; the deposit date kept); (c) the §2 Version 2.4.6 line (fact
relocated to Remark 4.5(iii)); (a) "That is a factor $\approx 60$
below the margin" at Lemma 4.3 (kept in Proposition 7.3(c)); (a) the
counterfactual "$q^{(\lambda-1)/2}$ ... no uniformity is claimed
outside it" in Proposition 5.1's proof (the Scope paragraph after
Lemma 4.4 and the rate paragraph); (c) "every error term must be
uniform in $q$" (signposting); (a) "Two derivations, produced
independently, reach the displayed bound" (Section 8, the blind
protocol); (a) the Decoupling and Dependency-structure paragraphs
compressed to one home each (Lemma F's independence of Lemma 4.4 and
the acyclicity, both retained); (c) the "$\approx 0.08/L^2$" of D.5
(not reproducible from the paper's stated problem; PHASE3 M-item;
lives in `window-hunt.md`); (c) "confirmed against the pinned source",
"the consolidated derivation is in the repository"; (a) Remark 4.5(i)'s
first sentences (now in the proof of Lemma 4.4 at the fixed points).

## Version 2.4.7 (6 Sep): the second external review applied (external-review/openai-critique-v246.md)

- The 5/6 distinct-zero bound in Section 5 is derived from the
  distinct-zero variant $s_1 + s_2 + p \ge \tfrac12(4\tr\widehat A_\chi -
  N_\chi(I') - \|\widehat A_\chi\|_F^2)$ proved with Lemma 3.2, averaged
  with the same inputs as the $s_1$ chain, in place of the per-site
  heuristic "$1 \ge (3m - m^2)/2$" (which does not apply to the
  truncated compression); $H_{\mathrm{dist}}(\lambda) := (3 - m(\lambda))/2$;
  the review package's parallel passage updated. The theorem's
  statement is unchanged.
- Theorem S: the $11/12$ clause stated as a liminf under the hypothesis
  for every fixed $\varepsilon$ (sanctioned statement edit; the
  previous wording was false for fixed $\varepsilon$).
- Definitions added in Section 1: $N_{d,\chi}(I)$, $\operatorname{avg}_\chi$,
  $\operatorname{avg} N$. Appendix E: "a threshold beyond which every
  prime satisfies all conditions"; the uniformity-in-$T$ paragraph
  labelled an observation. Section 9: the saturated input stated as a
  hypothesis; "quasi-RH-hard" scoped to the route analysed (two
  sites); "sharpest available" → "obtained by the present argument".
  Section 10: "$H_2(\lambda) \to 2/3$, the constant of Part I".
- Refuted: the review's FATAL item (the conjugation identity) is a
  PDF-extraction artifact; the source has the bar over the whole
  left side.
- **The buffer charge, corrected to $6D_0/T$** (found by the Fable
  verifier of the 5/6 repair as an aside, not by the review): Lemma
  3.2's $s_1(\chi)$ counts the buffered window $I'$, Theorem 1.1's
  $N^s_{0,\chi}(T,2T)$ counts $I$; the passage costs
  $\operatorname{avg} N_\chi(I' \setminus I) = (2D_0/T)(1+O(1/l))\operatorname{avg} N$
  on top of the $4D_0/T$ that the term $2N_\chi(I')$ of Lemma 3.2 costs.
  Section 5 had identified the return with A8's $4D_0/T$; Appendix E
  had identified the same $4D_0/T$ with $2N_\chi(I')$. The explicit
  display of Section 1 now bounds the theorem's own quantity with
  $6D_0/T = \tfrac{27}{32}(1+\varepsilon_0/4)^2(1+o(1))(\log q)^{-\varepsilon_0}$;
  condition A8 (Table 1) carries $6D_0/T$; A8's roots become
  $10^{16.33}$, $10^{7.65}$, $10^{4.69}$ (A8 still binds nowhere; Table 2
  unchanged); the off-diagonal-versus-buffer crossovers become
  $10^{29.43}$, $10^{22.76}$, $10^{13.98}$; the buffer term stays below
  $(2/3)/\log\log q$ throughout; at $\varepsilon_0 = 0$ the budget
  $2 - 27/32 - 4/3 < 0$ is vacuous (vacuity from $D_0/T \ge 1/9$). D.7
  quotes the new A8 roots. Theorem 1.1 and every threshold of Table 2
  are unaffected. Recomputed with audit-242/scripts/common.py; hostile
  Fable verification recorded in the WORKLOG.

## Version 2.4.8 (7 Sep): the chain audits applied (audit-247/)

Mathematics.
- **The scale of the congruence term** (Chains A and C, independently):
  Lemma 4.4's $4\pi bL(L+2)$ is a bound on the reduced second moment
  $\bar M$ (the source's (5.10) scale, main term $(b/2\pi)LTl^2$); on
  the scale of $\|\widehat G_\chi\|_F^2 = \bar M/(a^2L^2)$, normalized by
  $\operatorname{avg} N$, its rate is $8\pi^2(\lambda l+2)/(a^2\lambda l^2T)
  \asymp (\log q)^{-3-\varepsilon_0}$, not $8\pi^2\lambda(\lambda l+2)/T
  \asymp (\log q)^{-1-\varepsilon_0}$. Safe direction (a factor
  $a^2L^2 \ge 4$). Consequences executed: Section 1's display has the
  buffer $6D_0/T$ as its only explicit error term and names the
  congruence term inside $O(1/\log q)$; the crossover moduli
  ($10^{19.53}$, $10^{6.18}$; $10^{29.43}$, $10^{22.76}$, $10^{13.98}$)
  are gone (the term lies below both comparators for every $q \ge
  10^4$, maximal ratios $0.28$ and $0.20$); A8 carries the corrected
  term with $a = 1 - 2/L$, nominal roots $10^{7.84}$, $10^{5.32}$,
  $10^{4.40}$ (with the trace term's factor $2\pi\lambda T^{1/2}$
  restored: $10^{8.56}$, $10^{7.72}$, $10^{8.80}$), and is labelled a
  necessary condition; Table 2 unchanged. Lemma 4.4's Scope paragraph,
  Proposition 5.1(c), Section 5's rate paragraph, the T-gate (b), D.7
  and the Introduction corrected. The $16\pi(\log q)^{-\varepsilon_0}$
  term of the versions through 2.4.5 carried the same mis-scaling.
- **The B.6 envelope** (Chain C): defined with two branches, accounted
  with three; now the source's four-fold minimum
  $\min\{\|\varphi\|_1, 2/|r|, C_2/(wr^2), \text{Gevrey}\}$ with
  $C_2 := c_\varrho = 4\|\varrho_B'\|_\infty + 4\|\varrho_B''\|_1 \le 31.3$
  (the 2.4.6 notation note "$C_2 := \|(\varphi^2)''\|_1$" was wrong: that
  norm is $13.2$; the $31.3$ printed since 2.4.5 is the source's
  $c_\varrho$ of its (2.13)), mass $\Psi_0 \le 4 + 2\log(C_2L/4w)$ ($17.0$
  at $L = 86$), one-sided tail bound; the $(R2)$ constant named as
  undischarged in Section 1 (absolute, $C_2$ linear; the hostile
  verifier of the batch, audit-247/VERIFY-248.md, caught a double
  count of $\Psi_0$ and the sign of $J_T$'s effect, both fixed).
- **Lemma 3.2's statement** now carries the distinct-zero inequality
  (mirrored, both files); Lemma 4.3's statement drops "with density
  $l$" (its proof says the diagonal carries no density factor); $J_T$
  defined in Lemma 4.3's proof and listed as the third taper term
  (Section 1, Proposition 5.1(h)); the Section 1 list of what
  $O(1/\log q)$ carries made exhaustive; the distinct clause's display
  (buffer $3D_0/T$) and the identity $5/6 - H_{\mathrm{dist}} =
  \tfrac12(2/3 - H)$ stated; the height convention for off-line zeros
  and $N_{d,\chi}(I') = s_1 + s_2 + 2p$ stated; Table 1's A6 row carries
  $1 \le D_0$, A7's consumer is the passage $\widehat A \to \widehat G$,
  the tail passage added to T-gate (b); Corollary 3.5's $D_0 \ge 1$
  discharged through A3; Section 5's $X/q$ sentence corrected (the
  terms exist and are super-polylog small); $4\theta_0$; Proposition
  5.1(d)'s spurious $O(1/l)$ removed; Section 9's "0.14" sentence.

Second external review (ChatGPT, without the memo; external-review/
family-theorem-v247-referee-review.pdf, critique in
openai-critique-v247.md): no mathematical finding; "major revision,
not rejection"; its risk map (Sections 6–7, the normalisations of
(R1)–(R6)) is where the chain audits found the scale defect; it asks
for the Montgomery–Taylor theorem as the main theorem (decision for
Fredrik, PLAN-HUMAN) and for nominal labels on the printed roots
(done).
