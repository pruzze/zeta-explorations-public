# Unit B — Sections 5–7, style pass for 2.4.6

Source: `latex/family-theorem.tex` lines 1379–1902 (verified: `orig.tex`
is a byte-exact slice of that range). Sections styled: 5 "Assembly and
the parameter choice", 6 "The reduction through the source paper's §5",
7 "Uniform analytic transfers".

## 1. Numbers

Prose only: display bodies and theorem/proposition environment bodies
are excluded from the sentence statistics; each inline `$...$` counts
as one word. Script: `metrics.py` in this directory.

| | before | after |
|---|---|---|
| words | 2840 | 2652 (−188, −6.6 %) |
| sentences | 95 | 150 |
| average words per sentence | **29.9** | **17.7** |
| em dashes (`---` or U+2014), whole file | 27 | **1** |
| em dashes per 1000 words | 9.5 | 0.4 |
| longest sentence (words) | 105 | 49 |
| lines | 524 | 502 |

The one surviving em dash is inside the **frozen** statement of
Proposition 7.1 (`— \emph{not} as $\log q$`) and cannot be touched
under the freeze; it is filed as a sanctioned-edit candidate below.
The 105-word sentence was step (R2); the 49-word residue is the
display lead-in of Section 5, which is a list of three lemma insertions
and does not split further without breaking the display's grammar.

Register-model target (15–22 w/s) reached: 17.7.

## 2. Closing audit

1. `python3 scripts/math_freeze_check.py orig.tex unit.tex` → **PASS**
   (no frozen block changed, removed or added).
2. `python3 scripts/prose_lint.py unit.tex` → **zero blocklist hits**,
   exit 0; repetition report empty (no 6-gram repeated ≥ 3 times, no
   near-duplicate sentence pair above Jaccard 0.7). Reviewed.
3. Manual pass over every deleted mathematical assertion: section 4.
4. Scope-word watchlist diff (`all, only, exactly, exact, nonempty,
   empty, vacuous, uniform(ly/ity), at most, at least, for every,
   every, some, unique, single, strictly, identically, no, never,
   none, not, both, each, alone, verbatim, precisely`): four counts
   moved, each traced to a deleted process sentence and cleared —
   `uniform` 13→12 (only "conductor-uniform short-interval density
   theorem" in the deleted Lean-plan paragraph), `single` 3→2 (only
   "the single intentionally unproved declaration", same paragraph),
   `each` 8→6 (the two deleted meta sentences), `also` 2→1 (the old
   footnote's "see also"). No scope word inside a mathematical claim
   changed.
5. Build check: the styled unit spliced back into a scratch copy of the
   manuscript compiles under `tectonic` (warnings only — underfull
   boxes; no errors, no undefined references).

## 3. Change classes, with counts

| class | count | notes |
|---|---|---|
| sentence splits (no content change) | 60 | 95 → 150 sentences, less the 5 deletions below |
| em-dash removals | 26 | → sentence break (9), comma (8), colon (7), absorbed by a clause restructure (2) |
| mathematics-bearing parentheticals kept, restructured into clauses or sentences | 10 | e.g. "(per site $1 \ge (3m-m^2)/2$, equality at $m=1,2$)", "(where $mn \ge q-1$ makes the second branch active)", "($I \times I$, exactly as in the source's own proof)", "(the coefficient channel, item (a))" |
| whole parenthetical block de-parenthesised (carries mathematics + citation) | 1 | the `\cite[Thm.~B]{AF26}` provenance block after Prop. 7.3 |
| register replacements, equivalence-checked | 12 | listed in §5 below |
| sentences deleted with a ledger entry | 5 | §4 below |
| footnotes | 3 → 3 | one per section; §7's shortened from 7 lines / 5 repository paths to 5 lines / 3 paths, and re-hosted at the first repository mention (Prop. 7.1's proof outline) |
| repository file names in running prose | 1 → 0 | `\texttt{experiment-5.4/}` moved into the §7 footnote |
| information-preserving additions | 4 | §6 below |

## 4. Deleted-fact ledger

Classification: (a) duplicated elsewhere, (b) standard derivation
suppressed, (c) history/process, (d) retained/relocated.

**L1 — (a).** "The following proposition collects the bounds the chain
consumes, each with constants independent of $\lambda$, $q$ and
$\chi$." (§5, before Prop. 5.1). Deleted. The uniformity claim is the
statement of Proposition 5.1 itself: "Then, with implied constants
independent of $\lambda$, $q$ and $\chi$". Nothing else in the
sentence is mathematical.

**L2 — (c).** "Each is stated as a proposition with its proof, or with
the derivation the proof rests on and that derivation's location in the
repository, and with the qualifications its verification imposed."
(§7 introduction). Deleted: a description of the section's own format.
The repository location survives in the §7 footnote; the qualification
paragraphs follow Propositions 7.2 and 7.3 unchanged in content.

**L3 — (d).** "produced independently under the blind protocol of
Section~\ref{sec:methodology}" (Prop. 7.1, proof outline). Shortened to
"produced independently". The independence claim is retained in place;
the protocol pointer is relocated into the §7 footnote ("protocol in
Section~\ref{sec:methodology}"). No inequality, constant or scope
restriction was inside.

**L4 — (d).** "(\texttt{experiment-5.4/})" (Prop. 7.1, proof outline).
Relocated into the §7 footnote, where it is bound to
Proposition 7.1 by name. Also named in the closing note "Code, data
and provenance".

**L5 — (c) with (d) relocation.** "The derivation was independently
re-derived and re-verified against the pinned source." together with
its footnote listing `g2-weight-import.md`, `g3-diagonal-import.md`,
`g2g3-verification.md`, `experiment-5.4/` (frozen brief, two sealed
solutions, blind adjudication), `formalization-plan.md`, "see also
Section methodology". Deleted; the footnote is replaced by the shorter
one now hosted in Prop. 7.1's proof outline, which keeps
`experiment-5.4/`, `g2-weight-import.md`, `g3-diagonal-import.md` and
the methodology pointer. Dropped without replacement:
`g2g3-verification.md` and `formalization-plan.md` — the Lean inventory
is Appendix A.5 and the repository snapshot is named in "Code, data and
provenance". The block contained no inequality, constant, hypothesis or
scope restriction; the mathematical claim it introduced ("three
qualifications") is kept in full, re-anchored as "Three qualifications
attach to Proposition~\ref{prop:G2}."

**L6 — (a) with (d) relocation.** "Step~(R5) consumes the source's
(5.10) through the one-directional chain source~(5.10) $\to$ (R5)
$\to$ Lemma~\ref{lem:offdiag} (Section~\ref{sec:methodology},
\emph{Dependency structure}); with the derivation above, the chain's
source node is audited rather than imported." (end of the
three-qualifications paragraph). Deleted. Both assertions already have
homes: the one-directional chain is §6, *Decoupling* ("source (5.10)
$\to$ weight extraction $\to$ Lemma~\ref{lem:offdiag}'s counting"), and
"derived here, not imported" is the opening sentence of Prop. 7.2's
proof ("derived in this article's own normalisation rather than read
off the source paper's (5.10)"). The only unique content was the
pointer `(Section~\ref{sec:methodology}, \emph{Dependency structure})`,
which was **relocated** into §6's *Decoupling* sentence.

**L7 — (c).** "The derivation was independently re-verified as for
Proposition~\ref{prop:G2}; that re-verification imposed the two
restrictions that follow." → "Two restrictions attach to
Proposition~\ref{prop:G3}." Both restrictions, including the
$T^2 \gg \ell_{1,\chi}$ condition, the value
$\ell_{1,\chi}/T^2 \asymp (\log q)^{-3-2\varepsilon_0}$, the composite-$q$
mass bound $\ll \sum_{p\mid q}(\log p)^2$ and the Mertens estimate
$\sum_{p\mid q}(\log p)^2/(p-1) \ll (\log\log q)^2$, are retained
verbatim.

**L8 — (c) with (a).** The closing paragraph: "The remaining item is
meta-level: external review, and the full analytic §3–§6
formalization. The composite-$q$ Möbius layer is proved in Lean,
including the conductor-invariance lemma, with the main-theorem
specification the single intentionally unproved declaration; a 42-node
dependency plan of the analytic chain, with per-node status against
Mathlib and against the source campaign's own formalization, is
maintained in the repository, and eighteen of its nodes are importable
from the source campaign's Lean development, whose conductor-uniform
short-interval density theorem removes what was otherwise the plan's
largest analytic risk." Deleted entirely. Destination check, fact by
fact: the composite-$q$ Möbius layer with the conductor-invariance
step is Appendix A.5 (`FamilyTheorem`, "composite-$q$ Möbius including
the conductor-invariance-under-induction step"); the single intentional
specification `sorry` pending the full §3–§6 formalization is
Appendix A.5 verbatim; the vendored declarations from the source
development are Appendix A.5 ("a further 1063 declarations vendored
from that development … are imported, not claimed"); the Lean project
and the repository snapshot are named in the closing note "Code, data
and provenance". The 42-node plan, the eighteen importable nodes and
"the plan's largest analytic risk" are statements about a repository
planning document, not about the theorem: no inequality, constant,
hypothesis, quantifier or scope word is inside, and nothing there is
consumed by any proof in the article.

**L9 — register, no assertion change.** The emphatic auxiliary in "do
beat every $\log$-power" (§5, rate of the $o(1)$). The assertion "beat
every $\log$-power" is retained, and the subjunctive that carries the
mathematics — "they **would be** carried only by terms of the shape
$X/q$", true precisely because the classes are empty — was deliberately
**not** flattened to "are carried".

## 5. Register replacements (each checked as an equivalent assertion)

| was | is | where |
|---|---|---|
| "the explicit error display … **records** the crossovers" | "… **shows** the crossovers" | §5, rate of the $o(1)$ |
| "whose $\mathrm{OFF}/\mathrm{DIAG} = O(1/L)$ **the source campaign's record** justifies only under …" | "… **is justified** only under … (citation unchanged, in place)" | §5, import convention |
| "B.6 of that appendix **records** the exact **import specification this step uses**" | "Appendix B.6 **gives** the exact **specification this step imports**" | §6, (R2) |
| "in B.7, **closing** point (1)" | "in B.7, point (1)" | §6, (R6) |
| "the weights at its **source node**" | "the weights **of step (R5)**" | §6, Decoupling |
| "whose six-line proof **records** the $\mu$ shift" | "Its six-line proof **gives** the $\mu$ shift" | §7, after Prop. 7.3 |
| "the **closure** is stated in the window and not for all $T \ge 1$" | "The **statement** is therefore made in the window and not for all $T \ge 1$" | §7, restrictions |
| "Three qualifications are imposed by that **re-verification**" | "Three qualifications **attach to Proposition 7.2**" | §7 |
| "that **re-verification** imposed the two restrictions that follow" | "**Two restrictions attach to Proposition 7.3.**" | §7 |
| "(R5) Congruence off-diagonals **—** the weights derived." | "(R5) Congruence off-diagonals**:** the weights derived." | §6 heading |
| "(**see** Section~\ref{sec:stripthm}, …)" | "(Section~\ref{sec:stripthm}, …)" | §7, Part II |
| "**do** beat every $\log$-power" | "beat every $\log$-power" | §5 |

Kept deliberately: "$\chi$-blind" (technical, describes the proof's
independence of $\chi$); "the shared input **was verified** directly
against the source's (2.14)–(2.15)" (a single retained verification
statement whose deletion would lose the defence of the two-route
constant); "protocol in Section~\ref{sec:methodology}" inside the one
permitted §7 footnote.

## 6. Information-preserving additions (flagged for review)

1. "are of that order, and decay more slowly **than it** for
   $\varepsilon_0 > 1$" — the comparand (the buffer charge
   $4D_0/T$) was implicit when this sat inside a parenthetical
   attached to the buffer-charge clause; splitting the sentence made it
   necessary to name it. Correct as written: $1/L \asymp 1/\log q$
   decays more slowly than $(\log q)^{-\varepsilon_0}$ exactly when
   $\varepsilon_0 > 1$.
2. "**The modulus** $q$ enters $\mu_\chi$ additively through
   $\log(q/\pi)/2\pi$" — a subject added so the sentence does not open
   with bare math.
3. "the coefficient channel **of** item (a)" / "the archimedean channel
   **of** item (b)" — parenthetical apposition turned into a clause.
4. "**Finally,** $\mathcal D$ itself carries no density factor" — the
   third member of a list that became three sentences.

## 7. Sanctioned-edit candidates (NOT made; queued for the restructure)

1. **Proposition 7.1's statement is carrying its own commentary.**
   Frozen, so untouched. The block beginning "The decisive
   transcription fact, confirmed against the pinned source: the factor
   $l$ … therefore transcribes into the family as
   $\log T = (2+\varepsilon_0)\log\log q$ — \emph{not} as $\log q$",
   the clause "no power of $q$, and no positive power of $\log q$,
   survives anywhere in the error", and the closing "with two full
   powers of $\log q$ to spare" are proof or remark material inside a
   proposition statement. This block is also the sole remaining em dash
   in the unit and the source of the statement's length.
2. **Prop. 7.1's source-history parenthetical**: "(for the source's own
   envelope, its (2.18), the mass is $4 + 2\log\frac{C_2L}{4w}$, $C_2$
   the source's $c_\varrho$)". Carries a constant, so it may not simply
   be deleted; the destination is the proof outline or Appendix B.6.
3. **Prop. 5.1(d)** mixes shapes: "the buffer return satisfies
   $N_\chi(I'\setminus I) \ll D_0 l$, i.e. $2N_\chi(I')/\avg N =
   2(1 + 2D_0/T)$" — an equality presented as a restatement of a
   $\ll$-bound. Worth restating as two clauses in the restructured
   paper.
4. **Prop. 7.3's statement embeds the source's label apparatus**
   ("Proposition 5.6 and its ``\textbf{D.}'' paragraph;
   \cite[Prop.~5.4]{AF26}") and is immediately followed in running text
   by a v1/v2 label reconciliation. The provenance formula's keeper is
   "Notes on the two primary sources"; the statement should cite once.
5. **§6's step headings assert.** "\emph{(R2) End effects must be
   averaged first.}" is a heading that states a conclusion. Consider
   "\emph{(R2) End effects.}" with the assertion moved into the first
   sentence, uniformly across (R1)–(R6).
6. **Appendix B.7's item labels.** Step (R6) now cites "B.7, point (1)";
   B.7 itself labels them "Three closing points. (1)…". If the
   audit-log sweep reaches the appendices, rename there and keep this
   cross-reference in step.

## 8. Deferred

- **Deduplication proper** (the skill runs it *after* tightening).
  Two points in this unit are still told twice, both times legitimately
  enough that I did not adjudicate: (i) "the (R5) weights are derived
  in this article's normalisation, not read off (5.10)" appears at the
  end of §6 (R5) and as the opening of Prop. 7.2's proof; (ii) the
  relative error $\asymp (2+\varepsilon_0)(\log\log q)^2
  (\log q)^{-(2+\varepsilon_0)}$ appears three times — §6 (R2) prose,
  Prop. 5.1(f) and Prop. 7.1's display — but two of the three are
  inside frozen statements, so this is a restructure item, not a style
  item.
- **Acyclicity story.** The inventory's keeper for R6 is §6; this unit
  holds that keeper and I kept exactly one telling (the *Decoupling*
  paragraph), deleting the §7 restatement (L6). The §8 and Appendix B
  tellings are outside this unit.
- The Section 5 display lead-in remains 49 words. It is a list of three
  lemma insertions with their arrows and cannot be split without
  detaching the display from its grammar; splitting it would need the
  display's introduction rewritten, which the freeze forbids.
