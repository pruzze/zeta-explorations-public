# Assessment of the second ChatGPT review (referee_review_v246_english.pdf, 6 Sep 2026)

Review of Version 2.4.6-draft (build 6f9a684), produced from the
memo openai-review-prompt-v246.md. Archived as
external-review/referee_review_v246_english.pdf (md5
ea8f09b251f271d5864ca36ecf311006). Its counts: FATAL 1, SERIOUS 3,
MINOR 8. House protocol: every claim verified against the source
(latex/family-theorem.tex at 6f9a684), applied selectively,
rejections reasoned. Executed items became Version 2.4.7-draft.

## Verdicts

| # | Reviewer's severity | Verdict | Action |
|---|---|---|---|
| 1 | FATAL: "L(s̄, χ) = L(s, χ̄)" false | **Refuted.** The source reads $\overline{L(\bar s,\chi)} = L(s,\bar\chi)$ with the conjugation bar over the whole left side (Lemma 3.1, line 516; Lemma 3.4 Step 4, line 836). Conjugating the Dirichlet series termwise gives exactly this identity for every character. The reviewer's PDF-to-text extraction dropped the overline and read a false identity. | None. |
| 2 | SERIOUS: the printed 5/6 argument is a per-site heuristic | **Confirmed.** Section 5 wrote $N_d \ge (3\tr\widehat A - \|\widehat A\|_F^2)/2$ "per site $1 \ge (3m - m^2)/2$", which does not apply to the truncated compression. Lemma 3.2's proof already derives $s_1 + s_2 + p \ge \tfrac12(4\tr\widehat A_\chi - N_\chi(I') - \|\widehat A_\chi\|_F^2)$ and says "used in Section 5", but Section 5 did not use it. | Section 5 rewritten to average that variant with the same inputs as the $s_1$ chain; $H_{\mathrm{dist}}(\lambda) := (3 - m(\lambda))/2$ defined; the review package's parallel passage updated. Hostile Fable verification of the rewritten chain: see below. |
| 3 | SERIOUS: uniform-in-$T$ completeness delegated to the repository | **Confirmed, pre-existing** (our referee R3 E-8, downgraded in 2.4.6). | The paragraph now opens "What follows is an observation on the proof, not a theorem of this paper." Remark 1.3 already says "argues that ... extends". Option 2 (enumerate every $T$-occurrence) stays queued for the journal version. |
| 4 | MINOR: $N_d$ undefined | Confirmed. | $N_{d,\chi}(I)$ defined in Section 1 with the other zero counts. |
| 5 | MINOR: avg used before definition | Confirmed ($\operatorname{avg}$ first at the Section 1 display; defined in Lemma 4.1 and Appendix B). | Defined in Section 1; the later definitions stand (Lemma 4.1's is inside a frozen statement). |
| 6 | MINOR: $H_{\mathrm{dist}}$ undefined | Confirmed (Appendix E only). | Defined in Section 5; Appendix E writes $H_{\mathrm{dist}}(\lambda(q))$. The expansion $(1/3)/\log\log q$ checks against $(3 - m(\lambda))/2$ at $\lambda = 1 - 1/\log\log q$. |
| 7 | MINOR: "least prime" vs real thresholds | Confirmed. | "a threshold beyond which every prime $q$ satisfies all of them". |
| 8 | MINOR: Section 9 opening sounds unconditional | Confirmed (a fast reader's hazard). | "If the prime side supplies the saturated input ..., the rank–trace inequality evaluates ...". |
| 9 | SERIOUS: "quasi-RH-hard" overstates the obstruction analysis | **Confirmed in substance.** The analysis of the 17–24 August versions examined particular routes; the sentence read as a hardness claim on every unconditional approach, and the next sentence (added in 2.4.6) says the AF26 route was not examined. | Scoped: "along the route analysed there, sufficiency reduces to ... and an unconditional proof of that estimate would need zero-free-strip input of the strength assumed in Section 10"; the second occurrence reworded the same way. |
| 10 | MINOR: "sharpest available formulation" | Confirmed. | "the sharpest formulation obtained by the present argument". |
| 11 | MINOR: "the conclusion tends to the unconditional Part I" conflates constant and family | Confirmed. | "$H_2(\lambda) \to 2/3$, the constant of Part I; the family and the prime-side input remain different." |
| 12 | MINOR: Theorem S's "$11/12 - o(1)$ under ZFS$(2-\varepsilon)$ for each $\varepsilon$" | **Confirmed; a statement defect.** For fixed $\varepsilon$ the theorem gives $H_2(2-\varepsilon) = 11/12 - \varepsilon/12 + O(\varepsilon^2)$. | Sanctioned statement edit executed (Theorem S is not a mirrored statement): "If ZFS$(2-\varepsilon,\delta,B)$ holds for every fixed $\varepsilon > 0$, then $\liminf_{Q\to\infty} \operatorname{avg} N_0^s/\operatorname{avg} N \ge 11/12$." The capitalised "AND" of the statement fixed at the same time (a NOTES-E candidate). |

## What the review got right and wrong about the paper as a whole

Right: Lemma 4.4's involution proof sound; Propositions 5.1 and
7.1–7.3 an improvement with the $O(1/L)$ taper terms correctly
separated from the buffer-scale errors; Proposition 7.1 the place a
specialist checks most slowly (the $\log T$ transcription; our own
referees said the same); the Hua–Yang positioning proportionate and
"independent proof" the right phrase; Part II not harming Part I once
the conditional labelling is tightened. All consistent with our
three referee reports.

Wrong: the FATAL item is an extraction artifact (item 1). Its
severity table (FATAL 1) therefore overstates; the true tally of this
review is SERIOUS 3 (one pre-existing and already downgraded), MINOR
8, plus one MINOR that is a genuine statement defect (item 12).

Addendum (6 Sep, after the hostile verification of the repair of
item 2): the Fable verifier confirmed the repair and, as an aside,
found that the explicit error budget's buffer charge was 4D₀/T where
the theorem's own quantity costs 6D₀/T (the return from the buffered
window I' to (T,2T] had been identified with the charge already made
through 2N_χ(I')). Not a finding of this review; corrected in 2.4.7
and recorded in audit-242/V246-changes.md.

Net: one real proof-level defect in Part I (item 2), found by neither
the four-phase audit nor the three referee readings of 2.4.6 — the
printed sentence was a heuristic where the rigorous inequality sat
one section earlier, marked "used in Section 5". A lesson in the same
family as the freeze-script defect: a pointer that says "used below"
must be checked at its use.

**Correction (7 September 2026).** The review's positioning verdict
("the right combination of claims", "their prime side is different")
and our acceptance of it were wrong in one respect: Hua–Yang v2's
prime-side second moment (their Section 7) uses the same exact
orthogonality and the same involution bound for nm ≡ 1 as Lemma 4.4
(their (7.9)–(7.10), 24 August 2026); Selberg and Hiary–Zhao enter
elsewhere. Neither the review nor we checked their Section 7. Found by
the cold referee reading of 7 September (audit-247/COLD-READ.md, F35);
corrected in 2.4.8 with attribution.
