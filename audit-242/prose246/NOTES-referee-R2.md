# Unit R2 (Sections 5-10 of latex/family-theorem.tex, 2.4.6-draft)

Referee report: `audit-242/prose246/REFEREE-R2.md`.
Baseline for the freeze: `orig.tex` in this directory.

Closing audit:
- `math_freeze_check.py orig.tex unit.tex` -> PASS (13 frozen blocks in
  both).
- `prose_lint.py unit.tex` -> zero blocklist hits, no repeats, no
  near-duplicates (exit 0).
- Scope-word diff (all, only, exactly, nonempty, empty, uniform(ly), at
  most, at least, for every, some, unique, single, every, vacuous,
  never, no): two differences, both accounted for below (S6-6 adds
  "all of $\mathbb R$"; S8-3 drops the non-mathematical "no stake in
  the text"). Every other watchlist count is identical.
- Brace balance 0, environment begin/end counts equal, even `$` count.

## Applied

| Entry | Site | What was done |
|---|---|---|
| S6-3 | (R1), "They are carried, not dropped." | Sentence struck. |
| S6-4 | (5.6) sentence | "its proof is $\chi$-blind" -> "its proof does not use $\chi$". |
| S6-5 | (R2) | "so we run them on the \emph{averaged} kernel" -> "so they are applied to the \emph{averaged} kernel". |
| S6-6 | (R2) | "a flat ``$\ll l^2$ pointwise'' claim would be false on the unbounded region." -> "the bound $\ll l^2$ does not hold pointwise on all of $\mathbb R$." |
| S6-7 | (R2) heading | Heading -> "\emph{(R2) End effects.}"; new first sentence "Both errors must be averaged before they are estimated." |
| S7-6 | qualifications after Prop. 7.2 | Second qualification reduced to the report's one sentence, verbatim. See the deviation note below on the renumbering. |
| S7-7 | between Prop. 7.3 and its proof | Provenance paragraph moved inside `\begin{proof}` as its opening sentences; last sentence dropped. |
| S7-8 | proof of Prop. 7.3 | Framing sentence -> "Inspection of the source's \S5 proofs and of its \S7.3 shows that $q$ enters only through (a) and (b)."; the hedge "A completeness claim ... labelled as such here." struck; the three intervening sentences unchanged. |
| S7-9 | end of Section 7 | "The prime-side lemma of the 17--24~August versions (their Lemma~D) remains open." -> "The prime-side hypothesis $P(\lambda)$ of Section~\ref{sec:partII} remains open." |
| S7-10 | proof of Prop. 7.2 | Opening description struck; the proof begins at "Expanding". |
| S8-2 | end of the QC paragraph | "are in the repository (the closing note)." -> "are in the repository snapshot described under ``Code, data and provenance''." |
| S8-3 | QC paragraph opening | "Quality control was internal and adversarial: independent AI instances were repeatedly instructed to break the proofs." |
| S8-4 | QC paragraph, first repaired error | "a false claim that the opposite-sign argument applies verbatim to the same-sign off-diagonal, a real hole with a counterexample;" |
| S9-4 (1) | Section 9 opening | "The certificate of Lemma~\ref{lem:ranktrace}" -> "The rank--trace inequality of Lemma~\ref{lem:ranktrace}". |
| S9-4 (2) | after the closed form | "It certifies \emph{on the critical line} in addition to \emph{simple}." -> "The bound counts zeros \emph{on the critical line} as well as \emph{simple}." |
| S9-4 (3) | bandwidth $3/2$ sentence | "the certificate above gives" -> "the closed form above gives". |
| S9-4 (4) | Section 10, imports paragraph | "the certificate arithmetic of Section~\ref{sec:partII}" -> "the closed-form arithmetic of Section~\ref{sec:partII}". |
| S9-4 (5) | Section 10, *Proof architecture* footnote | "the endpoint values of the certificate are Lean-checked" -> "the endpoint values of $H_2$ are Lean-checked". |
| S10-3 | Section 10 run-in heading | "\emph{Which pieces of Part~I are imported, and under which bandwidth hypotheses.}" -> "\emph{Imports from Part~I.}" |
| S10-4 | Section 10, non-import paragraph | "Neither the companion note" -> "Neither the companion note of Section~\ref{sec:prior}". |
| cross-cutting: $\bar M$ | (R2), first main-text use | Added "with $\bar M$ the averaged main term of Appendix~B.6" after "$L^2\bar M \asymp (b/2\pi)L^3Tl^2$". |

Note on "rank--trace certificate": Section 10's
"Lemma~\ref{lem:ranktrace} (the rank--trace certificate)" is left
untouched. The report exempts that phrase (blocklist bullet: "certificate"
outside "rank--trace certificate"), and it is not one of the five
replacements S9-4 lists.

## Deviation from the instruction, recorded

**S7-6, "renumber Third to Second".** Not applied; the retained sentence
is the report's own replacement text, which begins "Second,". Applying
the renumbering on top of it would leave two qualifications labelled
"Second". The renumbering belongs to the report's *alternative* branch
("Strike, **or** keep one sentence: ... Renumber `Third' to `Second'"),
i.e. to the branch in which the second qualification disappears
entirely. Since the coordinator selected the "keep one sentence" branch
and required the replacement text verbatim, the paragraph keeps First /
Second / Third and the opening count "Three qualifications" is
unchanged. Applying the renumbering would additionally have forced
"Three qualifications" -> "Two qualifications", a number change the
freeze rule forbids without sanction.

## Not applied (per instruction)

S5-13, S7-11, C-9, the Proposition 7.2 statement split. Everything
already applied by the coordinator (S5-1 to S5-12, S6-1, S6-2, S6-8,
S7-1 to S7-5, S8-1, S9-1, S9-2, S9-3, S9-5, S10-1, S10-2, C-1 to C-7)
was left untouched and not second-guessed.

## Deleted-fact ledger

Classification: (a) duplicated elsewhere, (b) standard derivation
intentionally suppressed, (c) process history, (d) must be retained.

1. **S6-3** — "They are carried, not dropped." (of $\mathcal O_1$,
   $\mathcal O_2$). **(a)** — the immediately following sentence keeps
   the accounting: "The full accounting is written out in
   Appendix~\ref{app:decouple}, B.7: the objects, their weights, both
   bounds with explicit constants, and the main-term comparison." The
   two bounds $\mathcal O_1 \ll L^2X/(q-2)$, $\mathcal O_2 \ll XL/(q-2)$
   and "both $o(\mathrm{main})$ since $X/q \to 0$" stand unchanged in
   the same sentence pair.

2. **S6-6** — "a flat ``$\ll l^2$ pointwise'' claim would be false on
   the unbounded region." Replaced, not deleted; the assertion (the
   $\ll l^2$ bound is not pointwise on the unbounded region) is carried
   by the report's wording "the bound $\ll l^2$ does not hold pointwise
   on all of $\mathbb R$." Scope check: "on the unbounded region ...
   would be false" and "does not hold ... on all of $\mathbb R$" are the
   same negative claim; the surviving positive claims in the paragraph
   ("bounded $\ll l^2$ on compact windows", "the archimedean growth is
   absorbed by the ... Gevrey envelope") are untouched. **(d), retained
   in place.**

3. **S6-7** — the heading's assertion "must be averaged first" is not
   lost: it becomes the paragraph's first sentence, "Both errors must be
   averaged before they are estimated." **(d), relocated.**

4. **S7-6** — struck: "the composite constant was obtained twice, once
   by the route above and once by the source's own $\mathcal O_1$ route
   through $|\alpha_n^\pm| \le \pi bL$"; "These are \emph{not} two
   independent witnesses: both consume the same Plancherel value
   $\int\Phi^2 = 2\pi bL$ and the same $2/|\theta|$ oscillation bound,
   so a normalisation error would corrupt them identically."; "The
   shared input was verified directly against the source's
   (2.14)--(2.15)."
   - $\mathcal O_1$ route and $|\alpha_n^\pm| \le \pi bL$: **(d),
     retained** in the replacement sentence.
   - Plancherel value $\int\Phi^2 = 2\pi bL$: **(d), retained** in the
     replacement sentence, and independently in the proof of
     Proposition 7.2 ("With $\int\Phi^2 = 2\pi bL$ ... the per-pair
     weight is \emph{at most} $(bL/\pi)(1+O(1/q))$ ...").
   - the $2/|\theta|$ oscillation bound: **(a)** — displayed in the
     proof of Proposition 7.2 as
     $|\int_a^b e^{i\theta\tau}d\tau| \le \min(b-a,\,2/|\theta|)$.
   - "not two independent witnesses" / "a normalisation error would
     corrupt them identically" / "verified directly against
     (2.14)--(2.15)": **(c)** process history (an account of how the
     constant was double-checked and why the check is correlated).
     No inequality, constant or scope restriction is carried by these
     clauses; the first qualification already states that
     $(bL/\pi)(1+O(1/q))$ is an upper bound and not the actual size.

5. **S7-7** — dropped: "The regime is the one the source's own
   Remark~7.2(iii) calls ``not carried out here''." **(a)** — the
   source notes at the end of the manuscript carry it (Remark 7.2(iii)
   is one of the four v1-only items cited there). The report states this
   explicitly ("The last sentence duplicates the source notes ...; one
   telling suffices"). The surviving sentences keep the provenance
   facts: \cite[Thm.~B]{AF26}, the $\mu$ shift, the substitution
   $\Lambda(n) \rightsquigarrow \Lambda(n)\chi(n)$, the missing
   $\ell_{1,\chi}$ bookkeeping and the v1 labelling.

6. **S7-8** — replaced: "That these are the only $q$-entry points was
   checked against the source's own \S7.3 sentence and its \S5 proofs."
   **(d), retained** as a positive assertion: "Inspection of the
   source's \S5 proofs and of its \S7.3 shows that $q$ enters only
   through (a) and (b)." The scope word "only" survives, and the two
   sources of the inspection (\S5 proofs, \S7.3) survive.
   Struck: "A completeness claim over another author's proofs is weaker
   than a positive computation, and it is labelled as such here."
   **(c)** — epistemic framing, no mathematical content. The three
   channel sentences that constitute the inspection (Propositions 5.3,
   5.6, 5.7 and Lemma 5.2 through $|a_n|$; $q$ additive in $\mu_\chi$
   through $\log(q/\pi)/2\pi$; $\mathcal D$ $\chi$-invariant via
   $|\chi(n)|^2 = 1$) are unchanged.

7. **S7-9** — replaced: "The prime-side lemma of the 17--24~August
   versions (their Lemma~D) remains open."
   - "remains open" for the prime side: **(d), retained**, now attached
     to the object this paper actually names, $P(\lambda)$ of
     Section~\ref{sec:partII}.
   - "the 17--24~August versions (their Lemma~D)": **(c)** version
     archaeology; this paper has no Lemma D, so the label named nothing
     a reader could look up. What remains of $P(\lambda)$ is quantified
     in Section 9 (the obstruction analysis of the 17--24 August
     versions, the power-saving $L^2$ estimate, quasi-RH-hardness),
     which keeps the pointer to those versions where it is usable.

8. **S7-10** — struck: "The weight displays of Lemma~\ref{lem:offdiag}
   and of step~\textup{(R5)} are derived in this article's own
   normalisation rather than read off the source paper's (5.10)."
   **(a)** — Section 6, step (R5) says it: "Both weights, and the outer
   structure, are derived in this article's normalisation in
   Section~\ref{sec:gaps}." The proof's own body still shows the
   derivation (it reproduces the source's (5.10) with the same limits
   and outer factor $1/(2\pi^2)$), so nothing about the normalisation is
   lost.

9. **S8-2** — "(the closing note)" replaced by a named locator. No
   mathematics.

10. **S8-3** — struck: "Fresh AI instances with no stake in the text".
    **(c)** — process description; "independent AI instances" carries
    the same content. This is the source of the one "no" count
    difference in the scope-word diff.

11. **S8-4** — replaced: "a false ``case (i) applies verbatim'' claim in
    the same-sign off-diagonal". **(d), retained** in a form that names
    the argument rather than a label of a superseded proof: "a false
    claim that the opposite-sign argument applies verbatim to the
    same-sign off-diagonal". The identification of the label "case (i)"
    with the opposite-sign argument is the report's; it is consistent
    with Lemma 4.4's current two-paragraph proof (opposite-sign classes
    empty, same-sign classes by the involution). "a real hole with a
    counterexample" is unchanged.

12. **S9-4** — five vocabulary replacements, no deletion. Each was
    checked as an equivalent assertion:
    - "The certificate of Lemma~\ref{lem:ranktrace} then evaluates" ->
      "The rank--trace inequality of Lemma~\ref{lem:ranktrace} then
      evaluates": same referent (Lemma 4.1), whose frozen statement is
      an inequality.
    - "It certifies \emph{on the critical line} in addition to
      \emph{simple}." -> "The bound counts zeros \emph{on the critical
      line} as well as \emph{simple}.": both emphases preserved, no
      scope word changed.
    - "the certificate above" -> "the closed form above": refers to the
      displayed $H_2(\lambda) = 1 - 1/(3\lambda^2)$, which is what
      gives $H_2(3/2) = 23/27$.
    - "the certificate arithmetic" -> "the closed-form arithmetic":
      same referent, Section 9's closed form.
    - "the endpoint values of the certificate are Lean-checked" -> "the
      endpoint values of $H_2$ are Lean-checked": the endpoints named in
      Section 9 are $H_2(1) = 2/3$ and $H_2(2) = 11/12$; the Lean
      identifiers in the footnote keep their names.

13. **S10-3** — struck from the heading: "and under which bandwidth
    hypotheses". **(a)** — the paragraph body states the bandwidth
    conditions itself: the imported pieces are the
    "\emph{bandwidth-agnostic}" ones; the Gevrey window is "a
    \emph{standing} hypothesis here and not a convenience"; the tail
    carries over at a quadrupled constant with
    $D_0 \le 0.57\,l^2$ at $\lambda = 2 - \delta$; and
    Appendix~\ref{app:decouple} is excluded because Lemma F's hypothesis
    is $X < q/2$.

14. **S10-4** — locator only, nothing deleted.

15. **cross-cutting $\bar M$** — addition only.
