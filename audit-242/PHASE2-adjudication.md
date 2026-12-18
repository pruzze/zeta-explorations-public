# Final audit of v2.4.2 — Phases 2 and 3: adjudication of the agent reports

**Date:** 2026-09-05 00:11 (coordinator). Every finding below was re-checked against
the source (the tex, the Lean sources, the PDFs) before its verdict;
"CONFIRMED" means the coordinator reproduced it, "REFUTED" that the
source contradicts it, "CANDIDATE" that it is new mathematics awaiting
its own hostile verification. Resolutions are executed in the 2.4.4
baseline unless marked otherwise.

## B — blind re-proof of Lemma 4.4 (`PHASE2-reproof-B.md`)

Verdict PROVED-AS-STATED under $X < q/2$ — accepted. The proof-body
defects, all in material vacuous under the hypothesis:

- A1 (case (ii), the intermediate bound one logarithm short) —
  CONFIRMED: the chain gives $(L\log X/q)(1+\log X)\psi(X)$.
- A2 (the explicit constant $\log 4 + 4$ not derivable) — CONFIRMED.
- A3 (case (iii): "the weight is $\le 4n/j$" drops the factor
  $2\pi bL$; with it the "$(\log q)^3$-term" is $(\log X)^3\log q$,
  up to $(\log q)^4$ at $X \asymp q$, not $o(Tl)$ for
  $\varepsilon_0 \le 1$) — CONFIRMED. The class is empty under the
  hypothesis, so Theorem 1.1 is untouched; the text's claims for
  general $X$ were wrong.
- A4 (the $O(1)$ weight justified through $T \le (\log q)^{O(1)}$
  instead of $L = \log X < \log(q-1)$) — CONFIRMED.
- A5 ($\sum\Lambda(m)^2/m \ll (\log X)^2$ asserted) — CONFIRMED; the
  bound is Appendix B.3 Step 3's $L(L+2)$ and is now cited.
- A6/A7 (the diagonal is covered by the fiber count; the label
  "(iv)(a)" did not exist in the proof) — CONFIRMED.
- A8 (the statement's weight sentence names $m \equiv n$ only, not
  $m \equiv -n$) — CONFIRMED.
- A9 ($b$ unconstrained in the statement) — the notation paragraph
  before the lemma fixes $b \le 1$; no change.
- (d) the rate paragraph's arithmetic — CONFIRMED; the caveat that
  "derived constant $16\pi$" is the display's bound taken with
  implied constant $1$ — CONFIRMED.

**Resolution (2.4.4).** With $X < q/2$ in the hypotheses, cases
(i)–(iii) prove nothing the lemma claims and were partly wrong as
written: they are removed and replaced by the two-line emptiness
argument; the display becomes $\ll (\log qX)^3$ (the two vacuous
terms dropped — a sharpening the retained proof already gives); case
(iv) is rewritten with one representative per residue class (the
$2\sqrt X/q$ bookkeeping gone), the $O(1)$ weight from
$L < \log(q-1)$, the diagonal labelled (a) with the residue-root
enumeration restored, and the explicit bound
$8\pi b\,L(L(L+2))^{1/2}(1+\log q)^{1/2}$; the rate paragraph
states that bound, that it lies below $(\log qX)^3$ for
$q \ge 10^7$ (checked numerically, ratio $\le 0.86$ from there on at
$\varepsilon_0 \in \{0.5,1,2\}$), and that the $16\pi$ rate is
stated at the display's level. Deleted-fact ledger: cases (i)–(iii)
and the constant $\log 4 + 4$ (out of scope under the hypothesis,
erroneous as written; the 17–24 August versions and 2.4.3 remain
the record); the "second factor larger by $\sqrt{1+\log X}$"
parenthetical (obsolete).

**CANDIDATE, not applied (D2, D3, D8, D10).** B's sharper argument:
each $m$ has at most one same-sign partner across both signs (the
residues of $\bar m$ and $-\bar m$ sum to $q$, so one is below
$q/2$), the same-sign pairs form the graph of an involution, and
$\sum a_m a_{\sigma(m)} \le \sum a_m^2 \le L(L+2)$ gives the class
$\ll (\log X)^2$ with constant $4\pi b$, uniformly in $T$ — one
full power of $\log q$ better than the display, so the assembly's
slowest error becomes $O((\log q)^{-1-\varepsilon_0})$ and the
$16\pi$ of condition A8 disappears. This is new mathematics under
the project's rule: sent to a separate hostile verification
(`PHASE2-involution-verdict.md`, pending). If verified it changes
Theorem 1.1's explicit error display, A8, Table 2 and the crossover
discussion: a v2.5 integration item, Fredrik's decision (it is the
same finding as the J1 over-charge recorded in PLAN-HUMAN on 24/8,
now with an explicit constant and an elementary proof).

## C — Lean claims and the moderator read (`PHASE2-lean-register-C.md`)

- A1-1..3, A1-18 (the count 163 included a file outside the build that
  did not compile) — CONFIRMED. **Resolved by repair, not by
  recounting:** `ParityDecoupling.lean` fixed (seven tactic-level
  breakages, no statement changed, no sorry; commit 5904d6a), imported
  by the root, build green (8796 jobs), `#print axioms` clean on all
  nine declarations; all 163 own-file declarations are now in the import
  closure. A.5 says so explicitly, and states that 27 of them
  (`HeightAxis`) serve the height-axis extension, not this article.
- A1-4, A1-5 (Lemma F(ii) was the broken file; F(iv) is proved under an
  explicit Stirling hypothesis with thresholds $q \ge 5000$,
  $l \ge 4000$; B.1's footnote said (i)–(iii) and named Mertens as
  the gap) — CONFIRMED; A.5 and the B.1 footnote now say exactly what is
  proved and under which hypothesis.
- A1-6 (`lemma44_total` collects the crude case (iv); the article's
  parameter choice uses `lemma44_total_sharp`) — CONFIRMED; A.5 names
  both.
- A1-7 (the $H_2$ footnote named two declarations that do not prove
  the endpoints/monotonicity and one unrelated one) — CONFIRMED;
  footnote rewritten with `certificate_one/two/mono`,
  `mF_integral_left/right`, `certificate_support_two`.
- A1-8 (the Cauchy-estimate footnote over-states: the scalar chain is
  formalized, not the holomorphic estimate) — CONFIRMED; footnote
  rewritten.
- A1-9 ("corner evaluations are Lean-checked" names nothing) —
  CONFIRMED; the endpoint declarations named.
- A1-11 (scope of the "no sorry" claim about the upstream repository) —
  CONFIRMED; rephrased as the upstream's own account of its headline
  theorems; the repository's rename to `anthropics/formal-math` added.
- A1-10, 12, 13, 14, 16, 17 — TRUE as reported; no change.
- Axiom check: exactly one declaration depends on `sorryAx`, the
  intentional main-theorem specification.

Moderator read: 20 red-flag sentences. Executed in 2.4.4 the four that
are local: M-4 (the table-of-contents sentence in the abstract,
deleted), M-8 ("honest" deleted), M-14 (the section narrating that it
narrates, deleted), M-21 (the competitive clause "which the source
campaign did not have", deleted); M-25 resolved by the AF26-v2 edit.
The structural ones — §8's four narrative paragraphs (M-11, M-20,
M-23), the repository file names in main text and footnotes (M-13,
M-15), the Anthropic CDN preprint as primary source (M-2, M-26), the
status paragraph (M-10) — are the restructure's: they are exactly the
OUTLINE's "§8 compressed ~10:1" and the audit-log rule.

## F — information preservation against the 2.4.2 ledgers (`PHASE3-information-preservation.md`)

117 KEPT, 2 WEAKENED (+1 relocation), 1 LOST out of 120 verified
entries; the four historically lossy sites intact.

- LOST (sample-s4 (d)24, the flat-top-limit check) — CONFIRMED lost;
  restored as one clause in the §1 numerical-records footnote
  (1.41088 against $m(0.9) = 1.41111$, per character over
  $8\cdot10^4$ instances).
- WEAKENED (sample-s4 (d)23, closed forms checked against quadrature) —
  CONFIRMED; one clause in D.5.
- WEAKENED (s08 relocation: §8 pointed at B.5 for a recap B.5 no longer
  holds) — CONFIRMED; §8 now points at §6 and B.5.
- (b) the residue-root enumeration behind "at most one representative"
  suppressed as standard — CONFIRMED (the coordinator had flagged the
  same gap in Phase 1); restored in the proof.
- (c) Tables numbered 1, 2, 4, 5 after Table 3's death — CONFIRMED;
  renumbered 1–4 (the review package follows).
- (b) the "repository draft, Appendix B.2" collision — every occurrence
  carries the qualifier; no change.
- (c) the deleted A6 record no longer certifying the tightened A6 —
  CONFIRMED; §1 now records the computed $D_0/T \le 0.035$ for
  $q \ge 10^4$ at $\varepsilon_0 \in \{0.5, 1, 2\}$.
- Keeper map: the acyclicity story's two homes (§6, §8) left as they
  are; §8's recap is restructure material.

## A — the blind hostile read

The first reader (a single Fable agent over the whole 46-page text)
terminated on the API's 64k output-token limit before writing a line of
its report; nothing of it survives. Relaunched on the 2.4.4 text as two
section-split readers with an incremental-write protocol
(`PHASE2-hostile-read-A1.md`: §1, §3, Appendices A and C, with the AF26
imports they use; `PHASE2-hostile-read-A2.md`: §2, §4–§7, Appendix B,
the remaining imports and the dated claims against the AF26 v2 and
Hua–Yang PDFs). Both returned on 5 September; adjudicated here.

### A1 (§1, §3, Appendices A and C): FATAL 0, SERIOUS 1, MINOR 13, TASTE 8

- **S1-A with S3-E (SERIOUS) — CONFIRMED.** The Gram matrix G_χ was
  described ("the Gram matrix of the Weil Hermitian form against the
  lattice states") but never displayed; neither the transform
  convention nor the support of φ was stated, and the printed
  modulation e^{−iτ_k u} gives, under the source's convention, the
  window (−2T, −T] per character. (The reader's aside that a
  sesquilinear form "would be PSD" mistakes the Weil form, which is
  Hermitian and indefinite; the article's description was right but
  undisplayed.) Resolved in 2.4.5: §1 displays G_χ as the zero-side
  bilinear sum Σ_ρ m_ρ φ̂(γ_ρ − τ_k)φ̂(γ_ρ − τ_k′) with the convention
  φ̂(ξ) = ∫φ(u)e^{−iuξ}du, f_k := φ(u)e^{iτ_k u}, supp φ = [−L/2, L/2]
  with the flat top, and the remark that an off-line pair contributes a
  real symmetric block of positive index at most 1.
- S1-B (the explicit error display false as written: the buffer 4D₀/T
  of the same order and the +1/(log log q)² missing) — CONFIRMED; the
  display now carries (2/3 − H(λ(q))) with its expansion and 4D₀/T.
- S1-C, S3-G, S3-H, S3-I, SA-A, SC-A, TASTE 1, 2, 3, 5, 8 — CONFIRMED;
  fixed as proposed (s₂ := multiplicity ≥ 2 with the sets S₁, S₂ and the
  pair count p defined — S3-A; the attribution of the composite
  involution to AF26's proof of Theorem B — S3-B; the pull-back bound
  cited to AF26 Lemma 3.1 — S3-D; the density hypothesis for t ≥ 0 with
  the textbook references — S3-H; the counting rule for 163 — SA-A;
  the K ≤ 14 remark restated as a statement about the derived
  coefficient — SC-A).
- S1-D (the T-range uniformity rests on a repository audit) — CONFIRMED
  as a self-containedness gap; the paragraph now says which part is
  verified in the text (the three gates) and which is the audit's claim
  (their completeness).
- S3-F (Lemma 3.3's two "-shape" displays disagree by a factor w and
  carry the wrong derivative order; the optimisation lives in Lean) —
  CONFIRMED; A.3 now states the (k+1)-fold integration by parts with
  ‖ϱ_B^{(k+1)}‖, the optimisation inequality with its k, the Lean name
  and the k = 0 case; the proof of Lemma 3.3 defers to it.
- **S3-C — REFUTED.** The general-c form of the rank–trace inequality
  is attributed to the source preprint's Lemma 3.2; that preprint
  (local copy, p. 9–10) states it "for every c > 0" exactly as the
  article says. The reader could not open the preprint; the article's
  citation stands, and the proof is given in full anyway.
- Verified clean by A1: every Table 1–2 root and crossover, Corollary
  1.2's proof, Lemma 3.2 Steps 1–4, Lemma 3.4 Steps 1–4 with every use
  of 1 ≤ D₀ ≤ T/4 located, Corollary 3.5, A.1–A.4, Appendix C's
  constants and its K ≤ 14 claim, and the AF26 imports of that half.

### A2 (§2, §4–§7, Appendix B): FATAL 0, SERIOUS 0, MINOR 16, TASTE 6

All sixteen CONFIRMED and executed in 2.4.5: (4.1-1) the
"repository draft, Appendix B.x" citations of Lemma 4.1 — and the same
pointers in Lemma F's Step 6, Section 10, B.6's heading and B.7's
closing line — replaced by Stirling, item (G3)(b) and the Riemann–von
Mangoldt formula for L(s, χ); (4.1-2)/(5-4) the trace error's source
named correctly (the zero-counting remainder, converted lossily to
O(l/T)); (4.1-3) the false composite-q aside replaced; (4.2-1) the
parity-resolved identity stated exactly (χ ≠ χ₀, −(1 ± 1)/(q − 1));
(4.3-1) Lemma 4.3's error terms in the display's normalisation
(O(L² log L) + O(TL(log q)²/q), the latter void for X < q); (4.4-1)
the diagonal bound through the absolute weight; (4.4-3) the ε₀ = 2
numerical check moved inside the lemma's hypothesis (q ≥ 10¹⁴);
(5-1) the prime diagonal normalises to λ/3, the 1/λ being the
archimedean square of (R3) — corrected in Lemma 4.3's statement and
proof, in §5 and in §1; (5-2) "slowest-decaying" qualified by the
O(1/L) family; (5-3) λ(q) is not a fixed λ; (6-1) (R6) completed;
(6-2) (aL²)² tr Ĝ_χ² in place of an undefined G̃_χ; (7-1) Ψ₀ defined
as the article's own envelope mass; (B-1) Lemma F(iv)'s constants made
explicit with their thresholds (0.4775 l + 1.34; l²/4 from l ≥ 60,
0.229 l² from l ≥ 2700) and the downstream uses set to l²/4;
(B-2) the o(1) placed at the parameter choice; (B-3) the misquoted
second envelope moment replaced by the tail bound the lattice-tail
display uses. Verified clean by A2: Lemma 4.2 and Lemma F from
orthogonality, the m(λ₁) − m(λ) identity and its value, Lemma 4.4's
counting and its q ≥ 10⁷ claim, Remark 4.5(iii), B.4's band and root,
(G3)(b)'s constant 0.02981, B.7's bookkeeping and constants, the (G1)
transcription fact against AF v1's proof of Proposition 5.2, the
acyclicity, and every dated claim of Section 2 against the four PDFs.

### The 2.4.5 baseline

Freeze diff against 2.4.4: five displays changed (the G_χ definition,
new; Lemma 4.3's error terms; the §1 error display; B.6's envelope
inputs; the (G1) display's constant), the case (iv) Cauchy–Schwarz
display re-set as a two-line display; statements changed: the §1
definitions (φ's support and flat top, the transform convention, f_k,
G_χ, s₂, S₁, S₂, p), Lemma 3.4's density hypothesis (t ≥ 0), Lemma
4.2's parity form, Lemma 4.3, Lemma F(iv). Every other display,
statement and constant byte-identical to 2.4.4. Builds clean (no
overfull hbox; page-break vboxes of 1–3 pt), checker PASS, lint zero
hits and zero near-duplicates.

## E — the constants ledger (`PHASE3-constants.md`)

115 MATCH / 6 MISMATCH / 12 NOT RECOMPUTABLE over 133 printed constants
and claims; every Table 2 threshold and crossover, the exact squares,
the Appendix D rate constants (to 7 digits by an independent window
functional), Appendix C's constants and its two structural claims
(optimum at e^{2hT₀} = 3/2; the weak Selberg form fails at K = 14 and
holds at K = 15), the four finite-q counting claims of Lemma 4.4 at
every prime ≤ 2000, and Lemma F(i)–(ii) as exact identities (1.1·10⁻¹³)
by brute-force character enumeration. The six mismatches, all
CONFIRMED and executed in 2.4.4: M1 (3.34 → 3.37, the root's supremum
over ε₀); M2 (10^{93.5} → 10^{93.53}, rounded up like its siblings);
M3 (3.7·10⁻³ is the ε₀ = 0 value; "less than 3.7·10⁻³, 3.5·10⁻³ at
ε₀ = 1"); M4 (0.02980 τ⁻² is not an upper bound, the supremum being
0.0298048 — the one printed inequality false as stated; 0.02981;
nothing downstream consumes it, B.3 uses ≤ τ⁻²); M5 (the A.3 fit
e^{2.85−1.444√β} was measured on a roundoff-contaminated range; the
fit on 20 ≤ β ≤ 400 is e^{2.88−1.53√β}, R² = 0.9999, factor ≈ 2.3);
M6 (3.1006 → 3.1005, the exact ratio). The twelve NOT RECOMPUTABLE
items are listed in the report with reasons (measured fits, the
finite-L taper computations that E in fact reproduced under a
different label, the P_k recursion margin).

## The involution bound (`PHASE2-involution-verdict.md`)

**VERIFIED** by a separate hostile Fable pass (attack formed before
reading the candidate's write-up; brute-force enumeration independent
of the residue formula for all primes ≤ 3000 at four X-rules and to
q ≤ 10⁵ by residues; zero violations; the AM–GM/weight chain attains
exactly 1 at q = 5 and 17 and never exceeds it; the hypothesis X < q/2
is sharp — at X = (q+1)/2 the integer 2 has two partners). Sharpest
verified form: the same-sign classes contribute at most
(4πbL/log(q−1))·Σ_{m≤X}Λ(m)²/m ≤ 4πb·L(L+2), uniformly in T; the
assembly's rate becomes 8π²bλ(λl+2)/(log q)^{2+ε₀} ≈ 8π²bλ²(log q)^{−1−ε₀}
in place of 16π(log q)^{−ε₀}. Recorded in 2.4.4 as Remark 4.5(iii) with
its two-line proof; the thresholds of §1 (condition A8, Table 2, the
crossover discussion) are stated at the display's level and are NOT
recomputed in 2.4.4 — that recomputation changes Theorem 1.1's
explicit error display and is the v2.5 integration item recorded in
PLAN-HUMAN (it is the J1 over-charge of 24/8 with a proof and a
constant).
