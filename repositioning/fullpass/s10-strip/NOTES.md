# Style pass — §10 (The strip-conditional theorem)

2.4.2 treatment of `s10-strip/section.tex` (122 lines). Contract:
`.claude/skills/math-prose/SKILL.md` incl. round-2/3 amendments;
dispositions: `repositioning/PROSE-INVENTORY.md` (§10: C46 (V),
C47 (N, "keep the point, cut the framing"), blocklist #6 "Note
that"). Unit brief: Theorem S's statement frozen; the references to
§9's $P(\lambda)$ must keep working.

## Verification

- `python3 scripts/math_freeze_check.py orig.tex section.tex` — **PASS**
  (Definition ZFS, Theorem S incl. its display, byte-identical)
- `python3 scripts/prose_lint.py section.tex` — **zero blocklist hits,
  empty repetition report**
- $P(\lambda)$ references intact: "the named prime-side hypothesis
  $P(\lambda)$ of Section~\ref{sec:partII} — the family trace and
  second-moment asymptotics for the CLLR family …" untouched, and
  §9's frozen definition resolves it.
- Scope-word diff (watchlist): the only changes touching scope words
  are markup-only — `\emph{not}` → "not" (×2) and "not as
  transporting" → "it does not transport"; every negation and
  quantifier preserved.

## Word count

| | total (`wc -w`) |
|---|---|
| orig.tex | 889 |
| section.tex | 804 |
| reduction | −9.6% |

## Change classes

| class | count | sites |
|---|---|---|
| Inventory dispositions | 3 | **C46** deleted (version-history sentence "An earlier version … named §6 as the zero side; that was a scope violation …"); **C47** framing cut ("One honesty point uncovered in review:" dropped; the RH-strength-of-CLLR-Lemma-5 point, the conductor-1 containment, and the substitute-evaluation error bound all kept verbatim); **blocklist #6** "Note that this article's Appendix B is not among them" → "This article's Appendix~B is not among them" |
| Duplicate opener cut (Rule 2) | 1 | "The sharpest formulation the obstruction analysis permits." — keeper is §9's closing sentence (which now carries `\ref{sec:stripthm}`); the section opens "Fix $\lambda \in (1,2)$ …" |
| Meta-narration / reader address cut (Rule 1) | 2 | "This must be said explicitly, because" dropped (scoping facts kept verbatim); "Readers should therefore read Theorem S as assuming X, not as transporting Y" → "Theorem S therefore assumes X; it does not transport Y" |
| Audit/process narration cut | 5 | heading "Proof architecture and status (full ledger and round-by-round review record …)" → "Proof architecture (full ledger: repository, `strip-theorem.md`)"; "(written; Lean-checked at the corners)" → the section's one terse footnote; "(arithmetic independently re-derived)" dropped; "The two former outline-depth modules are now written and confirmed:" dropped (module mathematics follows verbatim); "the verification stamp … secondary: repository, `chls-resolution.md`); no open rows remain in the module ledger" compressed to "the derivation and its instantiation at this use site are Appendix~\ref{app:hls}" |
| Vocabulary map / register (Rule 1, equivalence-checked) | 7 | "consumes $X<q/2$" → "uses" ; "pole-pair evaluation itself consumes ZFS" → "uses"; "ZFS powers the small blocks via" → "enters the small blocks through"; "free-parameter discipline" → "constraints"; "is illegal for $\tau\ne\tau'$" → "is not valid for"; "the honest two-term kernel" → "the two-term kernel" (referent unchanged); "which ports verbatim" → "which carries over verbatim" |
| Citation-form fix | 2 | bare "(CIS)" → `\cite{CIS}` (bibitem key `CIS` = Conrey–Iwaniec–Soundararajan exists; the plain-text token was an unlinked citation); sentence-initial `\cite[Lemma~5]{CLLR}` avoided as "Lemma~5 of \cite{CLLR}" |
| Decorative `\emph` dropped | 2 | "is \emph{not} among them", "is \emph{not} imported" (the contentful `\emph{pointwise}`, `\emph{on the line}`, `\emph{simple}`, `\emph{standing}`, `\emph{bandwidth-agnostic}` kept) |

Kept deliberately: "(`strip-theorem.md` §2, §5)" in the negative
scope sentence (a citation for a load-bearing non-import claim);
"Lemma~P of the repository"; the entire quadrupled-tail-constant
parenthetical ($3\lambda/8$, $0.57\,l^2$ vs $0.14\,l^2$, the A6-row
disambiguation — all constants frozen); "and every budget closes"
(a quantitative closure claim, not decoration); "thins toward a
near-$1$ strip" (describes the actual narrowing of $[1/\lambda,1]$).

## Deleted-fact ledger

| fact | class | destination / justification |
|---|---|---|
| "The sharpest formulation the obstruction analysis permits." | (a) duplicated | §9's closing sentence (keeper): "…whose unconditional proof is quasi-RH-hard; the strip-conditional theorem (Section~\ref{sec:stripthm}) is the sharpest available formulation." |
| C46: "§6 is not the zero side" (the corrective content) | (a) duplicated | stated positively twice in the retained text: "Together with the certificate arithmetic of Section~\ref{sec:partII} these constitute the zero side" and "[§6's reduction] is Part~I's prime side for a single prime modulus" |
| "This must be said explicitly, because" | (c) meta-narration | the scoping facts ($X<q/2 \Rightarrow \lambda<1$ vs $\lambda\in(1,2)$) kept verbatim |
| "written" (module drafting status) | (c) process history | repository ledger `strip-theorem.md`, cited in the heading |
| "Lean-checked at the corners" | (d) relocated | the section's one terse footnote ("The corner evaluations are Lean-checked.") |
| "round-by-round review record" | (c) process history | `strip-theorem.md`, cited |
| "(arithmetic independently re-derived)" | (c) verification record | `strip-theorem.md`, cited; the constraints $\varepsilon_C<\varepsilon/2$, $\delta>2\varepsilon_C$ themselves kept |
| "The two former outline-depth modules are now written and confirmed" | (c) status history | both modules' mathematics (pole-pair identity; saturation residue) retained verbatim |
| "the verification stamp" | (c) audit vocabulary | Appendix C's own status line carries it |
| "secondary: repository, `chls-resolution.md`" | (a) duplicated | Appendix~C (`appC-HLS/section.tex`) cites `chls-resolution.md` itself |
| "no open rows remain in the module ledger" | (c) audit bookkeeping | per-module closure is asserted by the retained sentences; the ledger is cited in the heading |
| "One honesty point uncovered in review:" | (c) framing | the point itself kept in full (C47 disposition) |

## Repetition stories

"the family trace and second moment" — the §10 occurrence is the
$P(\lambda)$ hypothesis reference, inventory-marked benign, kept.
No keeper stories touch this section.

## Sanctioned-edit candidates

1. Theorem S's statement carries the parenthetical "(a standing
   hypothesis: the small-block module uses its quantified transform
   decay)" — hypothesis management inside a statement, same class as
   SANCTIONED-EDITS item 5 ($\mathcal T_q$); statement frozen, not
   touched.
2. Theorem S's conclusion clause "simple AND on the critical line;
   under $\mathrm{ZFS}(2-\varepsilon,\delta,B)$ for each
   $\varepsilon$: at least $11/12 - o(1)$" — telegraphic emphasis
   (capitalized AND) and a second conditional folded into one
   statement; a restructured-paper candidate for a two-part
   statement. Frozen, not touched.

## Deferred

Nothing deferred.
