# Unit F — Appendix A (Gevrey constants) + Appendix B (R2 decoupling)

2.4.6 sentence-level style pass, 5–6 Sep 2026. Protocol:
`repositioning/fullpass/PROTOCOL.md` + `.claude/skills/math-prose`
(rounds 2 and 3) + the 2.4.6 rule (≤ ~25 words/sentence, one
mathematical function per sentence, ≤ one em dash per paragraph and
never a third thought, semicolons only between parallel clauses).

## 1. Numbers

Measured with `metrics.py` (in this directory): frozen environments
(`lemmaF`, `align*`, `\[...\]`) stripped, `$...$` replaced by a
token, sentences split on `. ` boundaries, em dashes counted as
`—` / `---` outside math.

| | words | sentences | words/sentence | em dashes | per 1000 w | longest |
|---|---|---|---|---|---|---|
| **Unit before** | 3296 | 113 | **29.2** | 47 | 14.3 | **133** |
| **Unit after** | 3442 | 204 | **16.9** | **0** | **0.0** | **35** |
| App A before | 463 | 13 | 35.6 | 3 | 6.5 | 133 |
| App A after | 542 | 36 | **15.1** | 0 | 0.0 | 35 |
| App B before | 2833 | 100 | 28.3 | 44 | 15.5 | 105 |
| App B after | 2900 | 168 | **17.3** | 0 | 0.0 | 35 |

Raw `—` count in the file: 48 → **1**. The one survivor is inside
the frozen `lemmaF` statement, part (iii): *"uniformly in
$\tau \in \mathbb R$ — the bound does not depend on $\tau$ at all."*
It is byte-frozen and could not be touched; see §5.

The tool prints a 36-word "longest sentence" for the whole unit; that
is an artifact of the metric joining two real sentences across a
stripped display (B.6's opening). The true longest prose sentence is
35 words.

Word count rises 3296 → 3442 (+4.4%). This pass is not a cutting
pass: nearly every long sentence was *split*, which costs subjects
and connectives, and Appendix B is a proof appendix where every
clause is mathematics. Deletions were confined to process framing
(§4).

## 2. Closing audit

1. `python3 /Users/pruzze/Dev/zeta-explorations/scripts/math_freeze_check.py orig.tex unit.tex`
   → **PASS** (25 frozen blocks in OLD, 25 in NEW). Method note: the
   file was rebuilt *by construction* — `seg.py` split `orig.tex`
   into frozen blocks and prose gaps using the checker's own regex,
   only the prose gaps were rewritten, and `build.py` reassembled
   with the frozen blocks copied verbatim. The freeze cannot have
   been broken by an editing slip.
2. `python3 /Users/pruzze/Dev/zeta-explorations/scripts/prose_lint.py unit.tex`
   → **zero blocklist hits**, exit 0. One repetition report:
   `REPEAT x3: at the parameter choice of theorem`. Justified: this
   is the *fixed* global vocabulary replacement for "endgame", at
   three distinct mathematical sites (B.3 Step 4, B.4, B.7
   comparison). It occurred 3× in `orig.tex` too — no new
   repetition was introduced.
3. **Inline-math invariance** (`mathdiff.py`): all 427 inline `$...$`
   chunks of the original prose survive verbatim. Two additions:
   `$C_2$` (new explicit subject, §4 L4) and `$\lambda \to 1^-$`
   (§4 L2). Nothing lost.
4. **Scope-word watchlist** (word-boundary counts, `scopediff.py`):
   only three deltas, each accounted for —
   `only` 13→12 (the "For orientation only" framing, §4 D2),
   `not` 16→17 ("as opposed to merely $X<q$" → "not merely $X<q$"),
   `all` 10→11 ("for all $t>0$, $k\ge1$" → "for all $t>0$ and all
   $k\ge1$", the same quantification made explicit per the
   quantifier-hygiene rule). Every other watchlist word — *all,
   exactly, non-empty, empty, uniform(ly), at most, for every, some,
   unique, single, never, no, every, each, alone, verbatim,
   strictly, precisely, absent, upstream, downstream, acyclic* — is
   unchanged in count.
5. **Content-word diff of prose**: every content word whose count
   dropped is enumerated and classified in §4. No mathematical
   assertion is unaccounted for.
6. **LaTeX structure**: `$` count even (906), braces balanced
   553/553, `\[`/`\]` 22/22, `\begin`/`\end` 6/6. Every
   `\texttt{...}` token of the original survives except one
   duplicate `\texttt{HeightAxis}` (§4 D5).
7. **Display seams**: every frozen display/`align*` that ends in a
   comma is now followed by a lowercase continuation (`where`,
   `the factor …being`, `against the main term`, `i.e.\`,
   `a combination of`, `and, with the four sums`, `with $b\le1$`,
   `with absolute implied constants`, `with $\Psi_0$ entering`,
   `the minimum of`, `equivalently`, `are exact`, `since $\Phi$ is
   even`, `which is`, `using $L\le l$`). No sentence starts
   mid-clause after a comma.

## 3. Change classes with counts

| class | count | notes |
|---|---|---|
| Sentence split (one long sentence → 2–5 short ones), no words removed | **62** | the bulk of the pass; sentences of 45–133 words |
| Em dash removed by resegmentation (dash pair → sentence, or dash → colon/comma/semicolon) | **40** | includes 11 dash *pairs* that wrapped a mathematical aside |
| Step labels `Step n — title.` → `Step n: title.` | **7** | matches the approved register (`sample-s4/after.tex` uses `\emph{Step 1: …}`) |
| Parenthetical carrying mathematics promoted to its own sentence/clause | **14** | e.g. A.1's lossy-disc constant, B.6's $I\times I$/lattice-span argument, B.6's `(2.17)` renaming, B.7's Chebyshev provenance |
| Nested parenthetical unnested (no content change) | **9** | |
| Semicolon chain of 3+ thoughts broken into sentences | **8** | |
| Register replacement, equivalence-checked (§4) | **13** | |
| Lean identifiers / repo filenames relocated to the appendix map | **3 footnote-or-parenthetical containers** | A.1 ×2, A.3 ×1 — all five identifiers relocated into A.5, none lost |
| Restructure: A.5's 133-word file list → a mapping paragraph of short sentences | **1** | |
| Relocation within B.6: input **(b)** moved from the end of the $\psi$ discussion to the head of the two-input sentence | **1** | §4 L1 |
| Process/framing words deleted (nothing mathematical) | **7** | §4 D1–D7 |

## 4. Deleted-fact ledger

Classification: (a) duplicated elsewhere, (b) standard derivation
suppressed, (c) history/process, (d) retained/relocated.

### (d) retained or relocated — every one, with its destination

- **L1. `(b) a *pointwise* bound $|\nu(\tau)\nu(\tau')| \le B^2$ on
  the relevant region.`** — retained verbatim, **relocated** from the
  tail of the $\psi$ discussion (≈400 words downstream, attached by
  an em dash reading "…on half of it — and (b) …") to the head of
  B.6's "exactly two inputs" sentence, beside (a). Both labels are
  still consumed downstream: `For (a) take` before the $\psi$
  display, and `The substitution replaces (b) by
  $|W(\tau,\tau')| \le \bar B(\tau)\bar B(\tau')$`.
- **L2. `$H$-endgame`** (A.5, `\texttt{FamilyTheorem}`) — **retained,
  restated precisely** as *the $\lambda \to 1^-$ arithmetic for $H$*.
  Verified against `lean/ZetaGap/ZetaGap/FamilyTheorem.lean:73`,
  `Hfun_endgame`, docstring "The λ → 1⁻ endgame arithmetic:
  `H(1−δ) ≥ 2/3 − 2δ`". The banned word is gone, the referent is
  unchanged and now more specific.
- **L3. `$H_2$ certificate`, `counting closure`** (A.5,
  `\texttt{PartII}`) — **retained, restated** as *the closed form of
  $H_2$* and *the counting step*. Verified against
  `lean/ZetaGap/ZetaGap/PartII.lean`: `certificate_closed_form`,
  `certificate_one`, `certificate_two`, `certificate_mono` (the
  closed form and its endpoints) and `family_mean_square_counting`
  (the counting bound). "Closed form" survives elsewhere in the
  article's own usage (§ Part II: "evaluates in closed form"), so
  this is not the banned "closure records" sense.
- **L4. `(the source's $c_\varrho$; the symbol is changed here to
  keep it apart from the Gevrey exponent of A.3)`** — **retained**,
  promoted from a nested parenthetical to its own sentence with an
  explicit subject: *"The constant $C_2$ is the source's
  $c_\varrho$, renamed here to keep it apart from the Gevrey
  exponent of A.3."* This is a notational reconciliation with AF26
  that a reader comparing the two papers needs; kept under the
  reviewer-conflict rule (information preservation wins).
- **L5. Lean identifiers `pow_mul_exp_neg_le`,
  `cauchy_envelope_bound`, `pow_self_le_exp_mul_factorial`
  (A.1 footnotes) and `gevrey_optimize` (A.3 parenthetical)** —
  **relocated into A.5's mapping**, inside the
  `\texttt{CauchyEnvelope}` and `\texttt{GevreyOptimize}` entries.
  The containers died; every identifier survives (verified by a
  `\texttt{...}` token diff: nothing lost but one duplicate
  `\texttt{HeightAxis}` list entry, class (a)). A.1 and A.3 now
  carry no Lean markers, and Appendix A's Lean map sits in one
  place, A.5, which is what the rest of the article already cites
  ("see Appendix~\ref{app:gevrey}, A.5").
- **L6. The mathematics inside A.3's struck `(Lean: …)`
  parenthetical** — the optimizing choice **$k = \lfloor\sqrt
  x/3\rfloor + 1$** and **"the $k=0$ case covers $w|r| < 1$"** are
  both retained in A.3's running prose. Only the identifier moved
  (L5). Phrasing weakened deliberately from an argmin claim to
  *"which follows with the choice $k = \lfloor\sqrt x/3\rfloor+1$"*
  — intent-preserving, since the original asserted only that the
  bound holds, not that the minimum is attained there.
- **L7. `The certified Lean statement is the full chain … for all
  $t>0$, $k \ge 1$`** (A.1) — the **mathematical content is
  retained in full**: *"The full chain $k!(2/t)^k\e^{-2/(9t)} \le
  (k!)^2 9^k$ holds for all $t>0$ and all $k\ge1$; only the final
  $(k!)^2 9^k$ is consumed downstream."* The provenance word
  "certified" is relocated: A.5 states that
  `\texttt{CauchyEnvelope}` *carries the scalar chain of A.1–A.2*.
  Both scope facts (the wider range $t>0$, and that only the final
  bound is consumed) survive verbatim.
- **L8. `($\mathcal E_1$ is taken on $I \times I$, …)`** (B.6) — the
  whole 105-word parenthetical is **retained as four sentences**:
  the region, the divergence over $\mathbb R^2$ with its reason
  ($K_\infty = L\Phi$, $\int\Phi^2 = 2\pi bL > 0$ against
  $\nu \asymp \log(q|\tau|)$ on the diagonal strip), the
  $I'\times I'$ counterfactual with its defect (omitted lattice
  points at distance zero), and the conclusion that window and
  lattice span must be matched. Nothing dropped. (An intermediate
  draft of this pass lost the explicit subject "$\mathcal E_1$
  is taken on $I\times I$" to a generic "the region"; caught by the
  inline-math diff and restored as *"The region of $\mathcal E_1$ is
  $I \times I$"*.)
- **L9. `— no prime-part cancellation in $\bar M$ —`** (B.6) — the
  em-dash appositive is **retained** as *"which asserts no
  prime-part cancellation in $\bar M$"*. An intermediate draft wrote
  "the absence of prime-part cancellation"; the scope-word check
  flagged the lost `no`, and the original wording was restored.

### (c) history / process framing — deleted

- **D1.** `and the ledger is:` (B.7, before the coefficient split).
  Pure organizational connective. The three-item list it announced
  survives intact as three sentences.
- **D2.** `(For orientation only: …)` (B.3 Step 4) → the sentence now
  reads *"The dropped term is $O(X\log^2 X/q)$, …"*. The scope claim
  the framing carried — that this estimate is **not used** — is
  stated in the immediately preceding sentence ("simply dropped,
  with no estimate required") and reinforced by the word "dropped".
  The mathematics ($O(X\log^2X/q)$; $o(1)$ at the parameter choice
  of Theorem 1.1; $X/q$ decaying faster than every power of
  $\log q$; (i) then asymptotically an equality with the diagonal)
  is retained in full.
- **D3.** `Three closing points.` → `Three points remain.`
- **D4.** `the import record` (heading) → `the source import`;
  `the Lemma 5.4 import specification and its accounting` (heading)
  → `the Lemma 5.4 import and its accounting`. Headings only.
- **D5.** The bare `\texttt{HeightAxis}` entry in A.5's file list —
  class (a): the file is named in the same paragraph ("27
  (\texttt{HeightAxis}) serve the height-axis extension"), and
  `\texttt{HeightAxis.w1\_minus\_lower}` is untouched.
- **D6.** `the source campaign's development` → `the source
  development` (banned word "campaign"); `in the root module's
  import closure and built` → `reachable from the root module by
  imports and are built` (banned word "closure"); `162 closed` →
  `162 have complete proofs`. All three are equivalent assertions.
- **D7.** `as in the Proposition~\ref{prop:G2} record` → `as in
  Proposition~\ref{prop:G2}` (banned "record"). The cross-reference,
  which is the load-bearing part, is unchanged; the article uses
  "as in the Proposition~\ref{prop:G2} derivation" for the same
  pointer elsewhere in B.7.

### Register replacements, each equivalence-checked

`lives on / live on the same scale` → `is on / are on the same
scale` (×3; the metaphorical sense only — cf. the round-3 fatal
where "live" → "nonempty" changed an assertion; no quantifier is
touched here) · `enjoy` → `available to` · `as opposed to merely
$X<q$` → `not merely $X<q$` · `likewise for` → `and the same holds
for` · `the reason for preferring the integral-of-bump ramp` → `the
reason for taking the ramp as an integral of a bump` · `(recall
$K_\infty = L\Phi(\tau-\tau')$)` → `since $K_\infty =
L\Phi(\tau-\tau')$` (Rule 2: "recall" not licensed here) · `the
sufficient condition displayed above` → `the sufficient condition
above` (it is inline, not a display) · `the verification of this
step is (R2)'s own content` → `Verifying this step is (R2)'s own
content`.

## 5. Sanctioned-edit candidates (NOT made — they break the freeze)

1. **`lemmaF` part (iii) contains the unit's last em dash**:
   *"…$\ll L^2 \le l^2$ \emph{uniformly in $\tau \in \mathbb R$} —
   the bound does not depend on $\tau$ at all."* The dash attaches a
   restatement of the emphasised clause. Proposed for the
   restructured paper: end the sentence at *"uniformly in
   $\tau \in \mathbb R$."* and drop the trailing clause (it says the
   same thing twice — Rule 2), or make it a separate sentence.
   Statement-level, therefore queued, not executed.
2. **`lemmaF` part (iv) is a four-display statement carrying
   numerical example material** ($\bar B(\tau) \le 0.4775l + 1.34$,
   the $l \ge 60$ and $l \ge 2700$ thresholds, the sharp
   $0.385l+O(1)$ and $0.148l^2+O(l)$). Per the round-2 rule
   "example material does not belong in statements", the numerics
   belong in a remark after the lemma, with the statement keeping
   only $\bar B(\tau) \ll l + \log(2+|\tau|/T)$.
3. **A.5 should be a table, not a paragraph.** The round-2 amendment
   prescribes "a compact appendix TABLE mapping mathematical claims
   to Lean declarations". A.5 is now a well-formed mapping paragraph
   of short sentences, but a `tabular` would be better still. Not
   done here: adding a `tabular` adds a *new* frozen-class block,
   which is a structural change beyond a sentence-level pass.
4. **`\texttt{RankTraceCertificate}` / "the certificate of
   Lemma~\ref{lem:ranktrace}"** — the skill's fixed vocabulary
   asks for "certificate" → the actual normalized estimate, but the
   term is an established object name across the main text and a
   Lean file name. Renaming is a global decision, not a unit one.
5. **`B.6` still opens with a 36-word two-clause construction**
   spanning the $\mathcal E_1/\mathcal E_2$ display. It is the
   definition sentence and reads correctly; splitting it would
   require moving text across the frozen display.

## 6. Deferred / notes for the assembler

- **Cross-section repetition (PROSE-INVENTORY R6, R18, R19, R20):**
  the 2.4.2 pass already removed this unit's version-correction log
  (C55–C66) and the non-keeper acyclicity recaps; nothing of the
  kind remains. What is left of R6 in B.5 is a single
  cross-reference sentence ("the acyclicity of the resulting
  dependency graph is recorded in Section~\ref{sec:reduction}") and
  the leaf claim in B.7(2) — both are the compressed form the
  inventory asks for. R19 is already at "Per character $B$ is a
  power of $q$ (see (R2))".
- **`\S` vs "Section~\ref{}"** is mixed in the source (`\S5.4`,
  `\S\ref{sec:prime}`, `Section~\ref{sec:gaps}`). Left as found —
  normalising it is a global presentation decision.
- **Two `\cite[Lemma~2.2]{AF26}` in one sentence pair** (B.7,
  Montgomery–Vaughan). Both are in the original and both are
  load-bearing (one for the import form, one for the derivation of
  the bilinear case from the Hermitian one). Kept.
- **AF26 citation level** unchanged throughout: "cited at proof
  level" on Prop. 5.6, and the non-consumption note on
  `\cite[Prop.~5.5]{AF26}` is verbatim.
- **Reproducibility**: `seg.py` → `segments.json`;
  `new_prose_{a,b,c}.py` hold the replacement prose by segment
  index; `build.py` reassembles `unit.tex`. `metrics.py`,
  `mathdiff.py`, `scopediff.py`, `ctx.py` are the audit tools.
