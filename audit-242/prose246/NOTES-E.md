# Style pass 2.4.6 — unit E (Sections 8, 9, 10)

Sentence-level pass under `.claude/skills/math-prose/SKILL.md`
(incl. round-2 and round-3 amendments), `repositioning/fullpass/PROTOCOL.md`
and the 2.4.6 rule (<= ~25 words/sentence, one function per sentence,
at most one em dash per paragraph, semicolons only between parallel
clauses, audit-log vocabulary out of running prose).

Sections: 8 "AI-assisted methodology and provenance" (the process is
the subject here: facts about how the work was done are content, not
process history), 9 "Part II outlook" (dated facts about
Hua-Yang/AF26 frozen; AF26 is "released", never "published" — the
word does not occur in this unit), 10 "The strip-conditional
theorem" (Definition ZFS and Theorem S frozen; surrounding
discussion styled).

## Numbers

Method: comments stripped; `\[...\]` displays replaced by a token;
`$...$` replaced by a token; `\ref`/`\cite` by a token; sentences
split on ". " boundaries; em dashes counted as "—" plus "---"
outside math.

| metric | orig.tex | unit.tex |
|---|---|---|
| words | 1491 | 1511 |
| sentences | 41 | 83 |
| average words/sentence | **36.4** | **18.2** |
| em dashes | 9 | **0** |
| em dashes per 1000 words | 6.0 | 0.0 |
| longest sentence (words) | **136** | **40** |
| paragraphs (excl. frozen envs) | 9 | 12 |

Excluding the frozen Definition ZFS and Theorem S bodies (which
cannot be styled): 1416 -> 1436 words, 37.3 -> 17.9 words/sentence,
longest 136 -> 40.

Word count is up 1.3%: nothing was compressed away, the same content
is carried in 42 more sentence boundaries and the connectives they
need (information preservation over word count, reviewer-conflict
rule).

The longest remaining sentence (40 words) is the $P(\lambda)$
hypothesis in §9, whose two `whose`-clauses are the definition of
the hypothesis and are frozen prose-borne mathematics; splitting
them into free-standing assertions would repackage a hypothesis as
commentary, so it was not done. The next two (38, 37) are lists.

## Verification

- `python3 /Users/pruzze/Dev/zeta-explorations/scripts/math_freeze_check.py orig.tex unit.tex`
  -> **PASS** (4 frozen blocks in OLD, 4 in NEW: the §9 closed-form
  display, Definition ZFS, Theorem S, and Theorem S's display).
- `python3 /Users/pruzze/Dev/zeta-explorations/scripts/prose_lint.py unit.tex`
  -> **zero blocklist hits, empty repetition report** (no repeated
  6-gram reaches x3, no near-duplicate sentence pair).
- Scope-word watchlist diff (all, only, exactly, nonempty, empty,
  uniform(ly), at most, at least, for every, every, some, unique,
  single, not, no, none, never, must, strictly, precisely):
  identical counts throughout except `only` 3 -> 2. The one lost
  `only` is the mandated replacement of "records, as outcomes only"
  by "states without proof" (same assertion: AF26 v2 reports the
  proportions without proof). "returns only the three standard
  axioms" and "caught only in the grading" are intact. "a single
  named prime-side hypothesis" kept ("single" is a watchlist word;
  "one" was rejected).
- Word-level multiset diff of orig vs unit reviewed item by item;
  every lost token is either a connective, a mandated vocabulary
  replacement, or a ledger entry below.
- LaTeX sanity: braces balanced, `$` count even, three footnotes
  (one per section).

## Change classes

| class | count | notes |
|---|---|---|
| Sentence splits (no words removed; semicolon/colon/em dash/participle broken into sentences) | 42 new boundaries | 41 -> 83 sentences |
| Em dashes eliminated | 9 -> 0 | §9 x3, §10 x6 (one of them the `---` inside the tail parenthetical) |
| Math-carrying parenthetical lifted to its own sentence(s) (kept, per the 2.4.6 rule) | 4 | (i) §9 "the identity is hypothesis-free; its evaluation depends on a zero-free-strip input; see §10"; (ii) §10 the quadrupled-tail block ($3\lambda/8$, $D_0 \le 0.57 l^2$ vs $0.14 l^2$, the A6-row disambiguation) -> three sentences; (iii) §10 the symmetrization-factor/Mellin-evenness pair -> two sentences; (iv) §10 "(at conductor 1, which the hypothesis range contains)" -> clause |
| Audit-log vocabulary out of running prose (equivalence-checked) | 6 | "was closed under" -> "was proved under"; "a blind adjudication"/"the adjudication" -> "a blind grading of the two solutions"/"the grading"; "as outcomes only" -> "states without proof"; "the chain's source node" -> "source~(5.10)"; "the repository ledger (strip-theorem.md §2,§5)" -> "the repository file \texttt{strip-theorem.md} (§2,§5)"; "(full ledger: repository, strip-theorem.md)" -> the section footnote ("The full module-by-module account is …") |
| Footnote consolidation (§10) | 2 -> 1 | the run-in heading's repository pointer merged into the existing Lean-corner footnote; §10 now has one footnote and one in-prose file citation |
| Register fixes, no fact touched | 5 | "directed the program" -> "directed the work" (avoids reading as a computer program); "The method extends the inertia method" -> "The argument extends the inertia method"; "At $\lambda \to 1^+$" -> "As $\lambda \to 1^+$"; "plus" -> "and" (constant provenance); "Part I" -> "Part~I" (nonbreaking space, matching the rest) |
| Sentence-initial inline math removed | 2 | "$\mathrm{ZFS}$ enters the small blocks…" -> "The hypothesis $\mathrm{ZFS}$ enters…"; "$P(\lambda)$ is what $\mathrm{ZFS}$ is invoked to discharge" -> "It is $P(\lambda)$ that $\mathrm{ZFS}$ is invoked to discharge" (cleft, same emphasis) |
| Passive -> active | 2 | "had the zero side and the prime side read blind by two further instances" -> "Two further instances read the zero side and the prime side blind"; "with the aggregation exponents closing under" -> "and the aggregation exponents close under" |
| Paragraph breaks introduced | 3 | §9 before "The modular theorem" and before "Version~2 of \cite{AF26}"; §10 before "The $k = 1$ pole content" |

Deliberately unchanged: every display, Definition ZFS, Theorem S,
every constant, number, date and arXiv identifier; the $P(\lambda)$
definition wording that §10 refers back to; "close by the large
sieve", "closes conductors", "every budget closes" (mathematical
closing of estimates, not audit bookkeeping); the "(strictly: …)"
gloss on $B > 2 + \varepsilon_0$; "(the closing note)" locator in §8.

## Deleted-fact ledger

Every token removed that could carry content. No mathematical
assertion was deleted: there are no (b) entries, and every (d) entry
is retained in place or relocated within the unit.

| # | deleted / replaced | class | destination / justification |
|---|---|---|---|
| 1 | "blind" as the umbrella adjective on the protocol ("a pre-registered blind protocol" -> "a pre-registered protocol") | (a) duplicated | both components of the blindness are stated in the same sentence: "two solvers of different models sealed independently" and "a blind grading of the two solutions" |
| 2 | "as outcomes only" | (d) retained | rewritten as the mandated "states without proof"; the assertion (AF26 v2 gives the proportions without proof) is unchanged, and both numbers $0.811$, $0.905$ are intact |
| 3 | "closed" (of Proposition G1) | (d) retained | "was proved under a pre-registered protocol"; same assertion about the same proposition |
| 4 | "adjudication" (x2) | (d) retained | "a blind grading of the two solutions" / "caught only in the grading"; the blind third-party comparison and the fact that the shared error surfaced only there are both kept |
| 5 | "the chain's source node" | (d) retained | "source~(5.10)", the object the preceding sentence names as the head of the chain; graph-theoretic nickname dropped, referent unchanged |
| 6 | "the repository ledger" | (d) retained | "the repository file \texttt{strip-theorem.md} (\S2, \S5)"; the negative claim ("nothing there establishes (R1)--(R6) in that regime") and both locators kept, now as "Neither the companion note nor …" |
| 7 | "(full ledger: repository, \texttt{strip-theorem.md})" from the run-in heading | (d) relocated | §10's single footnote: "The full module-by-module account is the repository file \texttt{strip-theorem.md}; the endpoint values of the certificate are Lean-checked (…)"; the completeness word "full" was restored after a first draft dropped it |
| 8 | "likewise" (§10, the rank--trace item) | (a) duplicated | "Lemma blocks (…) and Lemma ranktrace (…) carry over verbatim" now states for both what "likewise" abbreviated for the second |
| 9 | "which is" before "precisely the case Lemma offdiag's scope note says would have to be redone" | (c)/syntactic | appositive; "precisely" (watchlist) and the whole scope-note claim retained |
| 10 | "see" in "see Section~\ref{sec:stripthm}" | syntactic | pointer kept as "(Section~\ref{sec:stripthm})" |
| 11 | "program" -> "work"; "method" (first occurrence) -> "argument" | (c) process wording | no fact; the division of labour, the extension claim and the citation are unchanged |
| 12 | "with" (§9 opener) -> "take" | syntactic | "At bandwidth $\lambda \in (1,2)$, take the $W(q/Q)$-averaged family … . The certificate … then evaluates in closed form" — the same two hypotheses govern the same conclusion ("then" preserves the dependence) |
| 13 | "carrying" / "certifying" / "surviving" participles | syntactic | promoted to finite verbs in new sentences ("It carries …", "It certifies …", "the identity survives …"); each retains its subject explicitly |

Verified retained verbatim (spot-checked against orig): the three
repaired errors and the "real hole with a counterexample" gloss; the
correlated-evidence caveat; "No external mathematician has reviewed
the argument"; the AF26 Lean pin (tag, commit, toolchain, Mathlib
hash, axioms, no `sorry`) and both of its verification boundaries
(one fixed primitive $\chi$, no family statement; the §7.2
interval-arithmetic ceiling not kernel-checked); the acyclicity
chain source~(5.10) -> (R5) -> Lemma offdiag; the Özlük--CLLR
identification with both citations; the endpoints $2/3$, $11/12$ and
monotonicity; $P(\lambda)$ and its two clauses; $(\lozenge\lozenge)$
and quasi-RH-hardness; the 17--24 August dating; AF26 v2's $0.811$,
$0.905$, $X \le Q^{2-\varepsilon}$, $H_2(3/2) = 23/27 = 0.852$; the
three GRH-weakening directions; every imported piece and the
quadrupled-tail constants; $C_{\mathrm{HLS}} = 16$; the aggregation
constraints $\varepsilon_C < \varepsilon/2$, $\delta > 2\varepsilon_C$.

## Sanctioned-edit candidates (NOT executed)

1. Theorem S carries hypothesis management inside its statement: "(a
   standing hypothesis: the small-block module uses its quantified
   transform decay)". Same class as SANCTIONED-EDITS item 5.
   (Carried over from the August s10 pass; still true.)
2. Theorem S's conclusion "simple AND on the critical line; under
   $\mathrm{ZFS}(2-\varepsilon, \delta, B)$ for each $\varepsilon$:
   at least $11/12 - o(1)$" — capitalized AND and a second
   conditional folded into one statement; candidate for a two-part
   statement. (Carried over.)
3. Definition ZFS's parameters are fixed in the preceding prose
   sentence, whose "(strictly: the hypothesis height must exceed the
   window height)" is the justification for $B > 2 + \varepsilon_0$.
   In a restructured paper the constraint and its reason belong in
   the definition.
4. §9's "modular theorem" is an informal prose statement with a
   repository citation, and $P(\lambda)$ is defined by apposition in
   running prose. Promoting either to a numbered environment would
   break the freeze; queued, not done.

## Deferred / flagged

- "certificate" is on the round-2 vocabulary map ("-> the actual
  normalized estimate"), but it is the name of the object in the
  frozen Lemma ranktrace ("the rank--trace certificate"). Replacing
  it in prose would desynchronize the prose from a frozen statement,
  so it stays; flagged for the restructure.
- §9's Lean-identifier footnote (seven identifiers) is kept as that
  section's single terse footnote. The audit-log rule's preferred
  home is the appendix Lean table; moving it is an appendix-side
  edit, out of scope for this unit.
- Repository file names surviving in running prose: "(repository,
  \texttt{part2-inertia-port.md})" in §9 and "the repository file
  \texttt{strip-theorem.md} (\S2, \S5)" in §10. Both are citations
  of where a result is (respectively, is not) established, which the
  2.4.6 rule protects; §10's second, non-load-bearing mention was
  moved into the footnote. "Lemma~P of the repository" likewise
  kept. §8 keeps its compact repository/toolchain list in its single
  footnote, as the brief allows.
- §8 mixes American and British spelling ("formalizations" /
  "formalisation", "labour"). Pre-existing; not touched, since a
  spelling sweep belongs to the whole document.
- §8's "(the closing note)" is a vague locator for the audit and
  blind-protocol materials. Left as found.
