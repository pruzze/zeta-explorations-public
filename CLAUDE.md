# CLAUDE.md — zeta-explorations

AI-assisted research project (Fredrik Prüzelius + Claude): the
family-averaged "two thirds" theorem for Dirichlet L-functions at
polylogarithmic height. Public record: doi:10.5281/zenodo.21980224
(concept DOI, resolves to the latest version).
The end goal is arXiv; Zenodo deposits are intermediate steps.

## Session startup

Read, in this order: WORKLOG.md (tail — the running log of record),
PLAN.md (open boxes; standing process rules near the top),
PLAN-HUMAN.md (Fredrik's pending decisions). The repo is the audit
trail and the single source of truth — sessions are expendable,
WORKLOG entries are not. The current state lives there, not in
this file.

## Standing rules (hard-won; do not relearn)

- **Language:** everything committed is ENGLISH; conversation with
  Fredrik in Swedish. Emojis in chat, never in files/commits.
- **Email:** NEVER send — draft only (Gmail via mcp gmail-pse);
  Fredrik clicks send. Outreach letters rest only on verifiable
  public facts; letters are recorded under letters/.
- **Subagents:** Opus default; Fable (explicit model param) only for
  frontier math, hostile verification, Lean proving. Never
  Sonnet/Haiku. Session effort is High.
- **Verify against the source:** claims about any paper are checked
  against the paper itself (download, read), never against a
  reviewer's summary. External reviews (Fredrik relays them; they
  are AI-written — "ta med en nypa salt") are applied SELECTIVELY:
  verify each claim first, reject with reasoning what does not
  convince, record the assessment in a *-critique.md file.
- **Agent-produced mathematics is a candidate until it survives a
  hostile Fable verification.** Never cite it in the article before.
- **Cite AF26 (arXiv:2608.13637) at proof/Lean level, never
  statement level, for Prop 5.2 and Prop 5.5** (confirmed errata,
  af-review.md). AF is arXiv-only: say "released", not "published".
- **WORKLOG timestamps:** run `date` BEFORE writing the heading.
- **Releases:** version stamps + build-id dance (id = content
  commit; id-bump commit follows); consistency checker must PASS
  (python3 scripts/check_consistency.py); tectonic builds both tex
  docs; presentation pass re-run after layout-affecting batches;
  STAGING FREEZE announced before Fredrik touches Publish (Zenodo
  flow: Claude fills forms in Chrome, Fredrik drags the >10MB
  tarball and clicks Publish).
- **Mirrored envs** thmE/corbridge/lemRT/lemOD are token-identical
  between family-theorem.tex and review-package.tex (checker rule
  1e) — edit both or neither.
- **Lean:** lake project at lean/ZetaGap (PATH needs ~/.elan/bin).
  NO sorry ever except FamilyTheorem.lean's intentional spec;
  resisting subgoals become named hypothesis-carrying lemmas.
  Campaign plan: formalization-plan.md (living document — record
  sketch corrections in place, dated).
