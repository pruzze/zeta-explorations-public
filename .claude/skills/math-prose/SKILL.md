---
name: math-prose
description: Style contract for all mathematical prose in this repo (Sodergren, 26 Aug 2026). MUST be loaded by every agent that writes or edits LaTeX/markdown prose for the papers. Encodes the three hard rules, the AI-prose blocklist, and the verification protocol.
---

# Math prose style contract

Source: specialist feedback on v2.4.1 (26 Aug 2026): chatty prose with
non-mathematical jargon; much repetition; uneven level (detailed
exposition of standard concepts mixed with proofs of new mathematics).
These three become hard rules. The register model is Hua-Yang
arXiv:2608.16034 (external-review/hua-yang-2608.16034v2.pdf): every
paragraph you write must be able to sit on one of their pages without
standing out.

## Rule 1 — Professional register, no filler

- State facts; do not narrate your enthusiasm about them. FORBIDDEN
  words/phrases in prose: "beautiful", "remarkable", "striking",
  "delicate", "subtle" (unless the subtlety is then exhibited),
  "powerful", "machinery", "the key insight", "the magic",
  "interestingly", "surprisingly", "it turns out that",
  "note that", "it is worth noting", "observe that" (just state it),
  "crucially", "importantly", "we emphasize that".
- No metaphors, no coined nicknames for objects that have standard
  names, no scare quotes around standard terms.
- No meta-narration: never "we now turn to", "having established X, we
  proceed to Y", "the reader may wonder", "as promised". Section
  structure does the signposting; prose does not.
- Roadmap paragraphs: at most ONE, at the end of the introduction,
  four sentences maximum.

## Rule 2 — Say it once

- Each definition, hypothesis, and remark appears EXACTLY ONCE, at its
  point of first use. Cross-reference by number thereafter (\ref), never
  by restatement.
- Never restate a theorem informally before or after its formal
  statement. The formal statement is the statement.
- "Recall that X" is allowed only when X was defined more than one
  section ago AND is used in a display; otherwise just use X.
- Run scripts/prose_lint.py before declaring any section done; every
  flagged repetition is either removed or justified in the commit
  message.

## Rule 3 — Uniform level

- The reader is a professional analytic number theorist. ZERO
  exposition of standard material: no explaining what a Dirichlet
  character, an explicit formula, a Gevrey class, Poisson summation,
  or a mollifier is. Cite and use.
- The detail budget is spent ONLY on what is new: new lemmas get full
  proofs; standard steps get "by partial summation" with a citation.
- If a paragraph would be at home in a textbook, delete it. If it
  would be at home in a survey, move it to a remark or delete it.
- Numerics: state computed constants with their provenance in one
  clause; no narration of how the computation felt.

## Math freeze (for style passes over existing text)

When editing existing verified text for style: display math, theorem/
lemma/proposition/corollary statements, constants, and proof
structures are FROZEN — byte-identical before and after. Only running
prose may change. Verify with scripts/math_freeze_check.py (extracts
and diffs all display environments). If tightening prose seems to
require touching a statement, STOP and flag it instead.

**Prose-borne mathematics is frozen content too** (27 Aug, learned
from a fatal): phrases like "the argument used in case (iv)", "under
the specialization ...", "provided that ...", "with a(n) = ..." are
mathematical data, and deleting apparently-verbal words can change an
assertion (deleting "the residue-choice engine of" turned "handled by
the same argument as case (iv)" into the false "belongs to case
(iv)"). No mechanical check sees this. Therefore: **a deleted-fact
ledger is MANDATORY** — every deleted or shortened sentence that
contains mathematics is classified in the section's notes as
(a) duplicated elsewhere (cite where), (b) standard derivation
intentionally suppressed, (c) process history, or (d) a fact that
must be retained (then retain or relocate it). No classification, no
deletion.

**Audit-log rule** (same review): Lean theorem identifiers,
repository filenames, numerical stress-test narration, item/repair
labels ((G2), (D2), "closed there") belong in the verification
appendix, never in main text. The main text states the mathematical
input and cites its location. A terse footnote "formalized in Lean;
see Appendix X" is the ceiling.

**Deduplication is a separate pass, run AFTER tightening**: the
style pass deletes chatter but does not notice that a valid
mathematical point is still made five times. After tightening, list
every mathematical point of the section and its locations; each
point keeps one home.

## Verification protocol

1. scripts/prose_lint.py <file> — zero blocklist hits, repetition
   report reviewed.
2. Register check: place your longest paragraph mentally on a page of
   Hua-Yang; if it stands out as chattier, rewrite it.
3. A hostile style reviewer (separate agent, persona: a terse
   specialist referee) reads the diff with the instruction "strike
   every sentence a number theorist does not need."

## Round-2 amendments (27 Aug, second external review)

**The deletion rule, refined (this caused two regressions):** an
explicit inequality, numerical constant, scope restriction, or
auxiliary counting fact that supports a NEW/NONSTANDARD argument is
NEVER deleted — not even when it lives inside a footnote, a
commentary paragraph, or a Lean-identifier footnote scheduled for
removal. The container dies; the mathematics is RELOCATED first
(into the proof, a remark, or a cited auxiliary lemma). Corollary:
before striking any footnote or commentary block, list the
mathematical facts inside it and give each a destination.

**Nonstandard terminology rule:** a coined term ("cycling average")
may only appear if the object is defined where first used, or the
term is replaced by an explicit lemma/counting statement. Never
delete a definition while keeping the term.

**Lean mapping:** neither dozens of identifiers in proofs nor a
single generic footnote — a compact appendix TABLE mapping
mathematical claims to Lean declarations. Main text cites the
appendix.

**Global vocabulary replacements (fixed):** "endgame (choice/regime)"
→ "the parameter choice of Theorem 1.1"; "standalone term" → "third
term" (or its number); "certificate" → the actual normalized
estimate; "fatal power of q" → the precise insufficiency; "declared
over-estimate" → state the inequality and its admissibility;
"cycling average" → the explicit counting statement.

**Sanctioned statement edits:** load-bearing restrictions belong in
theorem/lemma statements (e.g. X < q/2), and example material does
not belong in statements. Such edits BREAK the freeze and are
therefore queued in repositioning/SANCTIONED-EDITS.md for the
restructured paper — never executed silently during a style pass.

**Per-section closing audit (mandatory):** (1) the mechanical
statement/display/constant diff; (2) a manual check of EVERY deleted
mathematical assertion against the ledger.

## Round-3 amendments (27 Aug, third external review)

**Lexical replacements are mathematics edits.** The round-3 sweep
replaced the jargon word "live" with "nonempty" — a stronger
assertion, false at a boundary (X = q). Rule: when replacing a
flagged word inside a mathematical claim, the replacement must be
verified as an EQUIVALENT assertion, not merely a register upgrade;
when in doubt, use intent-preserving phrasing ("must be considered")
or restate the claim precisely.

**Scope-word watchlist for the invariance pass:** after every
rewrite, diff not only statements and displays but the scope words:
all, only, exactly, nonempty, empty, uniform(ly), at most, at least,
for every, some, unique, single. A one-word change among these is a
theorem change.

**Quantifier hygiene in new prose:** newly written arguments fix
their quantifiers explicitly (e.g. "fix a sign sigma" before a
plus-minus fiber count); a reader must never infer the intended
quantification.

**Reviewer-conflict rule:** when two external reviewers disagree
(one demands a fact restored, the next calls it clutter),
information preservation WINS — keep the fact, compress the
packaging, and record the conflict. Reaching reviewer-vs-reviewer
disagreement on packaging is the convergence signal.
