# OUTLINE — the repositioned paper

**Date: 26 Aug 2026.** Section-by-section plan for the repositioned
paper. Binding constraints: `.claude/skills/math-prose/SKILL.md` (three
hard rules; register model Hua--Yang arXiv:2608.16034v2) and PLAN.md's
"Repositioning style contract". Target length: **~25 pages.**

## Thesis

Not "we proved a theorem" — the 2/3 theorem at polylogarithmic height
is subsumed by Hua--Yang v2 (arXiv:2608.16034, 24 Aug 2026), who cite
our deposit. The paper's claim is structural: **every theorem in the
compactly-supported certificate class looks the way it does because
the architecture makes it so.**

1. The certificate architecture forces a height floor: in normalized
   window length, H ≳ log Q (Q = log q) — the two-sided lower bound
   (Poisson--Nevanlinna suppression budget), hostilely verified as
   VERDICT-V2 and telescoped in MAP.md Revision 3.
2. The floor is attained up to Denjoy--Carleman losses: compact
   support forbids analytic windows; the published Carleman note
   (doi:10.5281/zenodo.22096771) reaches
   H ≍ log Q · (log log Q)^{2+η}, and moved Hua--Yang's floor onto it.
3. The obstruction is architectural, not arithmetic: the same premises
   in F_q[t], where GRH is Weil's theorem, produce the same floor —
   harder. The floor is not evidence about zeros.
4. The independent polylogarithmic proof (Zenodo
   doi:10.5281/zenodo.21980224, deposited 17 Aug, seven days before
   Hua--Yang v2) becomes the worked application of the architecture,
   honestly positioned as an independent second route, not a record.
5. The Lean inventory (ZetaGap) is an appendix: the only
   machine-checked certification of the shared certificate layer.

## Global register decisions (before any prose is written)

- **The internal nicknames die at the door.** "The wall", "the
  landing", "the staircase", "blind strip charge", "the door",
  "Zone A--D", "budget" (as metaphor) are repo vocabulary, forbidden
  by Rule 1 (coined nicknames, metaphors). Print names: *height
  floor*, *lower bound for the admissible window length*, *strip
  contribution* e^{L|δ|}, *zero-density deletion*, *suppression
  estimate*. The map figure, if kept, is a labeled T-axis diagram
  with theorem references, not zone names.
- **Priority is dates and citations, never narrative.** One factual
  paragraph in §1: deposit 17 Aug; Hua--Yang v2 24 Aug, range
  containing ours, our deposit cited in their introduction and
  acknowledgements. No timeline drama, no "race".
- **One roadmap paragraph**, end of §1, ≤ 4 sentences.
- **Verification gates** (project rule: agent mathematics is a
  candidate until hostilely verified): §3's instantiation of the
  lower bound at ramp width w ≍ L (the prediction of Hua--Yang's
  floor) and all of §5's function-field results are currently
  CANDIDATE. Both must pass hostile Fable verification before the
  sections are drafted; the outline marks them ⚠.

---

## §1. Introduction (3 pp)

**Content.** Defines the method class in one paragraph (Weil explicit
formula tested against a Gabor system of compactly supported windows;
rank--trace certificate; family average) and lists its instances with
their height ranges: Alpöge--Furman (t-aspect), Hua--Yang v1
(mesoscopic) and v2 (near-microscopic to polylogarithmic), this
project's deposit (polylogarithmic). States the paper's two theorems
in rough form — the height floor H ≳ log Q for the class, and its
attainment up to Denjoy--Carleman losses — and the function-field
control result. One factual priority-and-citation paragraph (dates,
DOIs, Hua--Yang's citation of the deposit); one roadmap paragraph.

**Source.** the-landing.md §§1--3 (positions, verified rows only);
hua-yang-v2-assessment.md §§1, 3, 6; family-theorem.tex `sec:prior`
(salvage citations, not prose).

**Survives/cites/dies.** No formal statements. `sec:prior`'s Table 3
and regime-disjointness prose are obsolete (Hua--Yang v2) and die;
its citation stock is reused.

**Register risk: MAXIMAL.** This is where the repo's storytelling
voice (staircase/landing/race) will try to enter, and where
subsumption invites over-hedging (Rule from the reverse-audit
protocol: hunt over-hedging with the same energy as over-claiming).
Every sentence about Hua--Yang must be checkable against their PDF.

## §2. The certificate architecture (2.5 pp)

**Content.** The precise definition of the class the theorems
quantify over: window class (compactly supported flat-top; ramp
profile and regularity a parameter — Gevrey-s, Carleman-M, or
Paley--Wiener), Gabor lattice at bandwidth L, normalized Gram matrix
of the Weil form, the rank--trace inequality, and the three
structural premises the floor theorem consumes: (1) pointwise
suppression at adversarial zero positions, (2) the strip
contribution e^{L|δ|} of an off-line zero, (3) compact support.
Fixes the normalized height H = TQ and states what "a certificate
proves a proportion" means. Nothing here is new mathematics; it is
the common layer of AF26, Hua--Yang, and the deposit, so every
standard step is cited, not derived (Rule 3).

**Source.** family-theorem.tex `sec:setup` (notation, compressed
~5:1); VERDICT-V2 premise list (via MAP.md); hua-yang-v2-assessment
§1 (their normalization H = TQ, adopted for comparability).

**Survives/cites/dies.** From `sec:setup`: notation and the window
convention survive compressed; the ramp-width discussion (w fixed vs
proportional) survives in two sentences — it is load-bearing for §3's
two instantiations. Lemma `lem:ranktrace` (rank--trace) **survives as
a stated lemma** (it is the class's defining inequality; proof cited
to the deposit and to AF26 at proof level per the standing citation
rule). `lem:blocks` cited.

**Register risk.** Explaining standard objects (Gabor frames, Weil
form) to a general reader — Rule 3 violation. The reader knows what
these are; the section's job is only to fix the class and the three
premises.

## §3. The height floor (5 pp)

**Content.** The paper's first theorem: within the class of §2, a
two-sided lower bound — for ANY window, the margin satisfies
D₀ ≍ L up to the stated losses, and the suppression-times-strip
inequality forces normalized length H ≳ log Q. Proof from the three
premises: the Poisson--Nevanlinna growth bound gives the suppression
budget; an adversarial off-line zero configuration charges e^{L/2}
against it; the budget scales with ramp width. Then the two
instantiations: (a) fixed-width ramps (the deposit's windows) give
physical floor D₀ ≳ log log q, reproducing the deposit's T ≥
(log q)^{1+ε} territory; (b) ramp width w ≍ L (scaled Gevrey bumps,
Hua--Yang's windows) gives D₀ ≳ log log q / log q physical — their
v2 floor (log Q)^{1+η}/Q, to the exponent. Closes with the statement
that escaping the floor requires abandoning a premise, and that
premise (2) is the only known exit (zero-density deletion — the
mechanism of Hua--Yang §3); premise-(3) variation is bounded by §4.

**Source.** VERDICT-V2 (the verified two-sided argument); MAP.md
"WALL 2" block + Revisions 2--3 (telescoped statement, sliver
correction, w ≍ L instantiation); hua-yang-v2-assessment §3.

**Survives/cites/dies.** All new material; nothing from
family-theorem.tex except the window conventions of `sec:setup`
already imported in §2. ⚠ GATE: the w ≍ L instantiation and the
telescoped normalized statement are candidate mathematics
(hua-yang-v2-assessment house-rule note; MAP Revision 3) — hostile
verification (the queued O3 audit) is a prerequisite for drafting
this section.

**Register risk: HIGH.** Two failure modes: (i) the "predicts their
floor" triumph — state the coincidence of exponents as a proposition
with a proof, zero adjectives; (ii) "wall/budget/door" vocabulary
(see global decisions). The obstruction-theorem prose must read like
a lower-bound section of any analysis paper.

## §4. Attainment: the Denjoy--Carleman loss (4 pp)

**Content.** The floor of §3 is attained up to iterated-log losses,
and the loss is exactly the Denjoy--Carleman price of compact
support. G^1 = analytic admits no bump functions, so a compactly
supported window has Fourier decay no better than exp(−c t^{1/s}) for
some s > 1, which converts to a floor H ≥ (log Q)^{s+}; Gevrey order
and floor exponent are locked (Hua--Yang v2: s = 1 + η/2 against
floor (log Q)^{1+η} — two faces of one inequality, their §9/§12).
The Carleman class M_m = m!(log(m+2))^{2m} is log-integral-finite,
sits at the Denjoy--Carleman boundary, and yields decay
exp(−cD/log²(2+D)), hence H ≍ log Q (log log Q)^{2+η}: the floor up
to (log log Q)^{2+η}. Statement of the improvement theorem for
Hua--Yang's Theorem 2.1 (constants C_MT, C_d unchanged), with
construction and modified Prop 9.2 cited to the published note. The
remaining gap to H ≍ log Q, and the genuinely open endpoint H ≍ 1
(their §12 concurs), stated once.

**Source.** hua-yang-note/CARLEMAN-NOTE.tex (§§1--6; published,
doi:10.5281/zenodo.22096771 — cite, do not re-derive);
experiment-height-axis/TAIL-REWRITE.md §4 (background);
hua-yang-v2-assessment §3 (the s-η interlock).

**Survives/cites/dies.** The note's Theorem/statement survives as a
stated theorem with proof cited to the note. The K-box and Ingham
window results (MAP.md night work) appear only as one remark on
window-shape optimality; their constructions die here (the
function-field section explains why window-shopping is closed).

**Register risk: MEDIUM.** The temptation is to narrate the exchange
with Hua--Yang ("at their request", "they asked for details") —
process narration, forbidden. Also: "elegant/poetic" adjectives
about the Denjoy--Carleman boundary. The class is stated, the decay
is computed, the floor follows.

## §5. The function-field control (3 pp)

**Content.** The same three premises instantiated over F_q[t], where
L-functions are polynomials and GRH is Weil's theorem: the analogue
of §3's floor holds and is harsher — the suppression budget is
independent of the bandwidth, so localized certificates are
impossible outright, next to a true RH. Conclusion drawn once: the
floor is a property of the certificate architecture and carries no
information about zeros. Second conclusion: none of the premises is
archimedean; what is archimedean is the number-field case's leniency
(the harmonic weight 1/(1+t²) of the non-compact dual axis is what
makes D₀ ≍ L affordable), which bounds all premise-(3) variation and
justifies §4's closure of the window axis. Exact-arithmetic
verification data (Weil + explicit formula at 1e−14 over 393
characters; LP budget experiments) reported in one paragraph with
provenance, per Rule 3's numerics clause.

**Source.** experiment-function-field/FF-WALL.md (dictionary §2,
Theorem FF-B §3, computed ledger §§4, 6).

**Survives/cites/dies.** All new. ⚠ GATE: FF-WALL's confidence
ledger marks the dictionary and Theorem FF-B "PROVED (candidate —
pending hostile verification)"; that verification precedes drafting.

**Register risk: MEDIUM-HIGH.** "Stress test", "the wall hardens",
"cross-examined in a world where RH is true" — the repo's most
quotable prose lives here and none of it is printable. Also a Rule 3
trap: no exposition of what a function-field L-function is; cite
Weil, state the dictionary in a display, move on.

## §6. The worked application: the family theorem at polylogarithmic height (4.5 pp)

**Content.** The deposit's theorem as the architecture's worked
instance: for prime q, all non-principal characters, T =
(log q)^{2+ε}, at least 2/3 of zeros in (T, 2T] simple and on the
line and 5/6 distinct on average, MT variant 0.6725/0.8363.
Statement verbatim; proof compressed to the route's distinguishing
components, each stated as a lemma with proof cited to the deposit:
plateau-window envelope decay (no zero-density deletion), character
orthogonality + congruence counting on the prime side (no Selberg
average, no asymptotic large sieve), and the congruence
off-diagonal analysis (Lemma 4.4 case anatomy, the deposit's one
genuinely new prime-side computation). Position stated in two
sentences, dates and containment: independent contemporaneous proof
of the polylogarithmic cell (17 Aug); range strictly contained in
Hua--Yang v2's (24 Aug); the two proofs share the certificate layer
and differ in every other component, so the pair constitutes an
independent corroboration of the constants. The floor of §3 read
against this proof: the deposit's T ≥ (log q)^{2+ε} was the
fixed-ramp instantiation's doing; the verified improvement territory
T ≥ (log q)^{1+ε} (K-box margin) is where this route meets §3's
bound.

**Source.** family-theorem.tex `sec:setup` (statement), `sec:zero`,
`sec:prime`, `sec:assembly` (compressed to lemma statements +
citations); MAP.md Revisions 1--2 (the J1-corrected floor account);
hua-yang-v2-assessment §5 (what remains ours — facts only).

**Survives/cites/dies.** Theorem 1.1 (`theoremstar`) and Theorem
1.1-MT **survive verbatim** (statements). `cor:bridge` survives as a
statement, proof cited. Lemma statements surviving: `lem:trace`,
`lem:diag`, `lem:offdiag` (4.4); proofs all CITE. `lem:gevrey`,
`lem:tail`, `cor:tail`, `lem:chars`, the R2 decoupling, C_HLS, and
the Gevrey constants: CITE. The §5-reduction and gap-closure
apparatus: dies (it is the deposit's audit trail, not this paper's
content).

**Register risk: HIGH.** Over-hedging is the live danger: the
subsumption is stated once, in §1's priority paragraph and here in
one clause — not re-apologized at every lemma. Conversely, no
"independent second route" drum-beating; the phrase appears once.
Process narration (review rounds, repairs, the J1 story) is repo
history, not paper content.

## §7. Discussion: the remaining cells (1.5 pp)

**Content.** What the floor theory says about the class's frontier,
as a short list of precise statements: the endpoint H ≍ 1 is open
and is not a quantitative refinement away (agreeing with Hua--Yang
§12); zero-density deletion is the unique known premise exit and its
own floor is not yet characterized; the symplectic family's on-line
cell is empty for a reason that now has a name (the fixed-modulus
exactness of the prime side does not transfer; ALS-grade input
required — the-landing.md correction of 25 Aug). One paragraph on the
strip-conditional Theorem S as the conditional counterpart (cited to
the deposit). No program announcements, no "future work" padding.

**Source.** hua-yang-v2-assessment §3 (endpoint); the-landing.md §3 +
25 Aug correction; MAP.md Revision 3; family-theorem.tex Theorem S
section (citation only).

**Survives/cites/dies.** Theorem S: CITE. Lemma D / four-wall map:
dies.

**Register risk: MEDIUM.** Speculative-survey drift (Rule 3: if it
would be at home in a survey, cut it). Each open cell gets one
declarative sentence, not a prospectus.

## Appendix A. Lean inventory (1.5 pp)

**Content.** Table of the machine-checked layer (ZetaGap, Lean 4 /
Mathlib): the rank--trace certificate (W5 — the shared layer of all
three proofs in the class), the Gevrey optimization with corrected
signature (W3), the Lemma 4.4 weight layer (W1), the K-box envelope
(HeightAxis.lean, the elementary half of §4's decay), the family-
inputs interface (W2), and the intentional specification `sorry` in
FamilyTheorem.lean, declared as such. For each: statement provenance
(which paper lemma), what is kernel-checked vs hypothesis-carrying.
One sentence of scope: this is the only machine-checked
certification of the certificate layer in the literature; AF26's
formalization covers the t-aspect instance.

**Source.** lean/ZetaGap; formalization-plan.md; WORKLOG entries of
the Lean campaign (facts only).

**Survives/cites/dies.** The tex's `sec:gaps` Lean references die;
this appendix is written fresh from the repo state at drafting time.

**Register risk: LOW-MEDIUM.** "Kernel-stamped" is repo slang; the
print term is "verified by the Lean kernel". No celebration of
build-greenness.

**Page total: 3 + 2.5 + 5 + 4 + 3 + 4.5 + 1.5 + 1.5 = 25.**

---

## PRUNING MAP — family-theorem.tex → repositioned paper / 2.4.2

family-theorem.tex has 15 top-level `\section`s and **no
`\subsection`s**; the map is per section, with statement-level notes
where a section's contents split. Legend: **SURVIVES** = goes into
the new paper (possibly compressed); **CITE** = replaced by a
citation to the Zenodo deposit (doi:10.5281/zenodo.21980224);
**DIES** = deleted in the 2.4.2 pass, no successor. Line numbers from
the current tex.

| # | Section (line) | Fate | Notes |
|---|---|---|---|
| 1 | Setup and statement (189) | **SURVIVES** (split) | Notation + window conventions → new §2, compressed ~5:1. Theorem 1.1 (`theoremstar`, 262) → new §6 **verbatim**. `cor:bridge` (605) → new §6, statement only, proof CITE. Remark 675 → one clause. |
| 2 | Relation to prior work (741) | **DIES** | Table 3 and the regime-disjointness paragraph are obsolete after Hua--Yang v2. Citation stock reused in new §1; prose has no successor. |
| 3 | The zero side (928) | **CITE** (one survivor) | `lem:ranktrace` (956) statement → new §2 (defining inequality of the class; AF26 cited at proof level per standing rule). `lem:blocks`, `lem:gevrey`, `lem:tail`, `cor:tail`: CITE. |
| 4 | Averaged trace and second moment (1415) | **CITE** (statements survive) | `lem:trace` (1417), `lem:diag` (1622), `lem:offdiag` (1757, Lemma 4.4) statements → new §6; all proofs CITE. `lem:chars` CITE outright. |
| 5 | Assembly and the endgame (1993) | **CITE** | One paragraph of new §6 summarizes the assembly; the deposit holds the proof. |
| 6 | Reduction through the source paper's §5 (2115) | **CITE** | Import bookkeeping; a citation sentence in new §6 replaces it. |
| 7 | Declared gaps and their closure (2264) | **DIES** | Audit apparatus of the deposit. The deposit remains the record; no successor in the paper. |
| 8 | AI-assisted methodology and provenance (2588) | **SURVIVES** (compressed ~10:1) | One provenance-and-verification paragraph (methodology statement + hostile-verification protocol + Lean pointer), likely end of new §1 or front of Appendix A. |
| 9 | Part II outlook: family window at support 2 (2723) | **DIES** | Off-thesis program prose. |
| 10 | The strip-conditional theorem (2761) | **CITE** | Theorem S gets one sentence in new §7 as the conditional counterpart; proof and hypothesis apparatus stay in the deposit. |
| 11 | Part II prime side: Lemma D and the four-wall map (2884) | **DIES** | The four-wall map is superseded by the height-axis results (new §3 supersedes its role); Lemma D is open and off-thesis. |
| 12 | The Gevrey constants (Appendix A of deposit) (3003) | **CITE** | Constants quoted with provenance in one clause where used (new §§2, 6). |
| 13 | Freestanding family second moment: R2 decoupling (3070) | **CITE** | ~740 lines of proof; the deposit is the record. |
| 14 | Hybrid large sieve constant C_HLS = 16 (3812) | **CITE** | Constant quoted where used. |
| 15 | The Montgomery--Taylor variant (3975) | **SURVIVES** (statement) | Theorem 1.1-MT → new §6 verbatim (its constants equal Hua--Yang's, load-bearing for the corroboration point); proof CITE. |

**Checker note for the 2.4.2 pass.** The mirrored-environment rule
(checker rule 1e: statements token-identical between
family-theorem.tex and review-package.tex) applies to every
statement the map touches: any 2.4.2 edit to a surviving statement
edits both files or neither, and `scripts/check_consistency.py` must
PASS before and after. Surviving-verbatim statements (Theorem 1.1,
1.1-MT, `cor:bridge`, `lem:ranktrace`, `lem:trace`, `lem:diag`,
`lem:offdiag`) fall under the math-freeze rule: byte-identical
through any style pass.

## Drafting prerequisites (gates before sections are written)

1. ⚠ §3: hostile verification of the telescoped floor statement and
   the w ≍ L instantiation (queued O3 audit). Without it §3 has no
   citable theorem.
2. ⚠ §5: hostile verification of FF-WALL's dictionary and Theorem
   FF-B (its own ledger demands it; referee attack surface named
   there: the subharmonic Poisson step and the TV/Abel constant).
3. Verify-at-source pass on load-bearing external rows reused in §1
   (the-landing.md honesty box: CKLT, CIS Thm 3, Goldston--Suriajaya
   at minimum).
4. `scripts/prose_lint.py` on every drafted section; hostile style
   referee on the assembled draft; register check against a Hua--Yang
   page (SKILL.md protocol).


## Addendum 5 Sep 2026 (from the final audit and the ChatGPT read of 2.4.5)

- Rename the B.6 envelope constant: `c_ϱ` is used both for the Gevrey
  exponent 2/3 and for ‖(φ²)″‖₁ (Appendix D says so); the print version
  uses one symbol per constant.
- Notation: l / ℓ / L collide visually; choose ℓ for the density scale.
- (G1)–(G3) and Table 3 become a Uniformity Proposition (λ ∈ [λ₀, 1),
  X < q/2, every error term with λ- and q-free constants), λ(q) a
  corollary.
- The alternative target (A) of PLAN-HUMAN 5/9 — the same theorem as an
  independent proof — is the conservative sibling of this outline; if
  chosen, this outline's §§3–5 become the companion.
