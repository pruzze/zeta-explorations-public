# Style pass — §3 (The zero side)

Calibrated 2.4.2 treatment per `repositioning/fullpass/PROTOCOL.md`;
contract `.claude/skills/math-prose/SKILL.md` (all three rounds);
dispositions: `repositioning/PROSE-INVENTORY.md` §3 entries (U2, U3,
U4, C19, C20/R14, C21, C22, C54-twin). Register model re-read
(`repositioning/sample-s4/after.tex`). Unit brief: lem:ranktrace's
statement and every display FROZEN; Step 4's averaged-transfer prose
handled conservatively (the parenthetical deletion is the only change
inside Step 4 besides "consumes"→"uses" and dropping the "(no cycle)"
label — the load-bearing relations "after family averaging",
"controlled in family average only" are untouched).

## Verification

- `python3 scripts/math_freeze_check.py orig.tex section.tex` —
  **PASS** (all 4 lemma statements, the corollary statement, and all
  displays incl. the 4 multline* blocks byte-identical).
- `python3 scripts/prose_lint.py section.tex` — **clean** (exit 0;
  zero blocklist hits, empty repetition report).
- Scope-word diff (all/only/exactly/every/some/…): every changed
  occurrence sits inside a deleted narration passage or is
  preserved verbatim; "only a matter of reading this display" →
  "binds only this display" keeps the scope. No quantifier moved.
- Environment/brace balance checked (4/4 lemma, 1/1 corollary,
  4/4 proof, 4/4 multline*, braces balanced).
- AF26 citation discipline: all proof-level citations retained
  unchanged; one citation ADDED at proof-commentary level
  (\cite[\S3]{AF26} in the Bombieri attribution sentence, per U3's
  disposition). No statement-level AF26 citation introduced.

## Word count

| | total (`wc -w`) | prose tokens (`prose_lint.strip_tex`) |
|---|---|---|
| orig.tex | 3485 | 2455 |
| section.tex | 3173 | 2145 |
| reduction | −9.0% | −12.6% |

§3 was one of the cleanest sections in the inventory (9 defect
sites), and U2's main mass is locked behind frozen displays (see
sanctioned-edit candidate 1), so the reduction is structurally
smaller than §4's.

## Change classes

| class | count | sites |
|---|---|---|
| Version-history / process deletions (V/N) | 5 | C19 (corroboration note inside lem:ranktrace proof, 11 lines); C20/R14 (Step-4 "Versions through 2.4" parenthetical, 8 lines); C21 (footnote version history); A6 numeric-check parenthetical + repository filename; Lean-identifier footnote collapsed to the terse appendix pointer |
| Uneven-level compressions (U) | 3 | U3: Bombieri paragraph, both verbatim quotes → one attribution sentence citing Bom00 + AF26 §3; U4: "(Gevrey-2 optimization)" gloss cut, measured-decay aside cut (C54 twin), Lean footnote collapsed; U2 (partial): proof-opening \emph dropped, otherwise blocked — see candidates |
| Repetition cut to keeper (R) | 1 | R14 (the Step-4 parenthetical is one of its two sites; the B.6 site belongs to the appB unit) |
| Meta-narration trims | 3 | "and recorded again at the end" (lem:tail opening); "(no cycle)" label (assertion retained in the same sentence); C22 framing "are recorded here because" |
| Register / vocabulary map | 8 | "consumes" → "uses" ×2; "the certificate" → "the inequality" (same referent, lem:ranktrace's own statement); "the endgame choice" → "the parameter choice of Theorem~1.1" (sample's fixed phrasing); "Note $g$ is decreasing" → "The function $g$ is decreasing"; decorative \emph dropped ×3 (Sylvester's law, "not" scale-invariant, "not" conjugation-invariant) |
| C22 essay compression | 1 | framing sentence halved, "It is, however, only a matter of reading this display" folded into "one that binds only this display", reader-advice closer deleted; ALL mathematical content of (i) and (ii) retained verbatim |

Mechanical replacements applied: 18, every one asserted unique
before substitution.

## Deleted-fact ledger

**(a) duplicated elsewhere (cite):**
1. Measured Gevrey decay $\e^{-1.444\sqrt\beta}$ ("is sharper") →
   twin at App A (inventory 3049–3051; C54 "keep once at most" —
   the constants appendix is the keeper). The robustness clause
   "only some $c_\varrho > 0$ enters the theorem's shape" is KEPT
   in place.
2. C20 parenthetical's mathematical core (the per-character transfer
   is unavailable because a log-power estimate does not absorb
   $q^c$) → stated by the retained Step-4 prose ("a single character
   with an off-line zero … would make $\Frob{\Ghat_\chi}$ a power of
   $q$ … so the factor is controlled in family average only").
3. C21 footnote's "nothing downstream changes — cor:tail absorbs any
   fixed power of $l$" → cor:tail's proof ("the surviving prefactor
   $C_\varrho^2 L D_0\log(qT) \ll l^4$ is polynomial in $\log q$").
4. C22 reader advice ("use that form, or keep the exponent as
   $\lambda\varepsilon_0/8$") → its content is the retained pair of
   sentences: "Condition A7 and the assembly of
   Section~\ref{sec:assembly} both carry
   $\e^{-\lambda\varepsilon_0 l/8}$" + the retained exact-factor
   bound $\theta_0 \ll l^4(qT/2\pi)^{-\varepsilon_0/16}$ at
   $\lambda \ge 1/2$.
5. Bombieri v1/v2 verbatim quotes → the attribution claim retained
   as one sentence with \cite{Bom00} + \cite[\S3]{AF26}; the
   rank-and-positive-index characterization retained.

**(b) standard derivation intentionally suppressed:**
6. "(Gevrey-2 optimization)" — pedagogical label; the optimization
   itself ($k \approx \sqrt{w|r|}/3$) and the resulting stretched
   exponential are retained.

**(c) process history (repository is the changelog):**
7. C19: the independent-corroboration note for Step 1's $c = 2$
   inequality (unitary-minimization route, stationarity forces
   $[A, B_U] = 0$, three scalar squares; Lemma 3.4 of the unsigned
   informal note, 10 Aug 2026) — audit material per the audit-log
   rule; preserved in
   `external-review/anthropic-informal-note.pdf`; relocation
   candidate flagged below.
8. C20 credit narration (external adversarial review, 23 Aug 2026,
   `external-review/openai-critique-v241.md`) — R14: both sites
   deleted; one credit clause in §8 is the s08 unit's call.
9. C21 version clause ("not the $\sqrt{D_0} \asymp l$ recorded in
   the outline of earlier drafts").
10. A6 numeric check ($D_0 < T/2$ for every $q \ge \e^3$,
    $\varepsilon_0 \ge 0$) + filename
    `boundary-conditions-audit.md` §5.1 — repository retains; the
    mathematical claim ($D_0/T \to 0$ at the Theorem-1.1 choice)
    is retained in prose.
11. Lean identifiers (`cauchy_envelope_bound`,
    `pow_self_le_exp_mul_factorial`, `pow_mul_exp_neg_le`) and the
    $P_k$-recursion margin check ($\ge 16\times$ for $k \le 16$;
    `gevrey_constants.py`) — collapsed to the section's one terse
    footnote "Formalized in Lean; see Appendix~\ref{app:gevrey}."
    per the audit-log rule; the mapping lives in the appendix and
    repository.
12. The source's novelty claim inside the v2 quote ("not aware of a
    previous use of rank and positive index together with a
    second-moment evaluation") — the source's own priority remark,
    recoverable from the citation.
13. Meta-labels: "(no cycle)", "and recorded again at the end",
    "are recorded here because" — assertions they decorated are
    retained in full.

**(d) must retain — retained in place (nothing relocated out of the
unit):**
14. U2's two port-required facts: non-scale-invariance (units
    $\Ghat_\chi = G_\chi/(aL^2)$) and sharpness at multiplicities 1
    and 2 — both kept verbatim (minus one decorative \emph).
15. Condition A7 written out with
    $C_\varrho^2 = (2\e^{9/2}/I_b)^2 = 6.56\cdot10^8$, the binding
    admissibility at $\varepsilon_0 \ge 1$; both thresholds
    ($q \ge \e^{\e^9} \approx 10^{3519}$ for the rounded exponent,
    $q \ge \e^{\e^2} > 1617$ for the exact factor) — kept.
16. $D_0 \asymp l^2$ two-factor provenance (one $\sqrt{D_0}$ from
    Step 3's $r$-integral, one from Step 4's shell sum) — kept as
    the shortened footnote.

## Sanctioned-edit candidates (recorded, NOT made)

1. **U2 full compression is freeze-blocked.** The inventory's
   compress-to-citation for Step 1 of lem:ranktrace would orphan the
   second multline* (the eigenvalue chain), which is a frozen
   display; its supporting prose is therefore retained. Executing
   U2 as written requires a sanctioned deletion of that display
   (and then the one-line proof "split $Q = Q_+ - Q_-$ and apply
   von Neumann; \cite[Lemma~3.2]{paper}").
2. **lem:ranktrace's statement references "Step~4 below"** — a
   frozen statement pointing into its own proof's step numbering;
   statement-level cleanup for the restructured paper.
3. **lem:blocks' bracket title "ports verbatim"** — process
   vocabulary inside a frozen statement title.

## Deferred / flags for other units

- R14's optional credit clause (external adversarial review) → s08
  unit, one clause at most.
- C54 keeper: this unit deleted the §3 twin; the appA unit should
  keep (at most) the 3049–3051 telling.
- C19's corroboration record: if it survives anywhere in the
  article, the verification appendix is the place; content is
  preserved in the repository either way.
