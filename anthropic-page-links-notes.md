# Anthropic research-page link sweep

Scope: the two remaining artefacts linked from
`anthropic.com/research/riemann-zeta` that the repo had not read
(the *informal note* and the *transcripts*), plus the three arXiv
references and Bombieri 2000 cited on that page.

Date of sweep: 15/8. No `.tex` file was edited.

Files read:

- `external-review/anthropic-informal-note.pdf` — 5 pp, 191 249 bytes,
  md5 `cf3eaeca…`, pdfTeX-1.40.25, **created 10 Aug 2026 19:03:29 CEST**
  (i.e. the same day as source-paper **v1**, three days before the
  silent v2 revision). No `/Title`, no `/Author`, no `/URI` annotations.
- scratchpad `anthropic-transcripts.pdf` — 116 pp, Chromium/Skia print,
  `/Title` = *"Transcripts of Claude sub-agents E2 and E2-pairs,
  typeset and annotated"*. **Skimmed only, per brief.**

---

## 1. The informal note

### 1.1 What it actually is

Title (its only heading, set as a sentence, with the British-ish
misspelling): **"67% of the zeroes are on the line."**

**It is not a précis of the paper's headline theorem. It is a
self-contained proof of the *stronger* Montgomery–Taylor constant,
straight through, with no `2/3` way-station:**

> **Theorem.** `Σ_{ζ(ρ)=0, Re ρ = 1/2, T ≤ Im ρ < 2T} 1 ≥
> ( 3/2 − (1/√2)·cot(1/√2) − o_{T→∞}(1) ) · Σ_{ζ(ρ)=0, T ≤ Im ρ < 2T} ord_ρ ζ`
>
> with `3/2 − (1/√2)cot(1/√2) = 67.25…%` marked under the brace.

Two things to notice about the statement itself:

- **Left side counts distinct on-line zeros (`Σ 1`), right side counts
  all zeros with multiplicity (`Σ ord_ρ ζ`).** So it is the *on-line*
  proportion, in the paper's `N₀` (not `N₀ˢ`) reading. There is **no
  simple-zeros statement anywhere in the note**, and no `5/6`
  distinct-zeros statement.
- `3/2 − (1/√2)cot(1/√2) = 2 − R(ψ_MT)` exactly, where
  `R(ψ) = [∫ψ² + ∬|u−v|ψ(u)ψ(v)] / (∫ψ)²` is v2's Lemma 5.6 window
  functional. The note reaches the certificate `2 − R(ψ)` with the
  Montgomery–Taylor window **hard-wired from line one**:
  `ψ(x) := cos(√2 x)·1_{|x| ≤ 1/2}`, declared in the Notation section
  with footnote 3:
  > *"This is the minimizer of `ψ ↦ [∫ψ² + ∬ψ(u)ψ(v)|u−v|]/(∫ψ)²` and
  > the provenance of the `3/2 − (1/√2)cot(1/√2)`."*

### 1.2 (a) Authorship and tone — human, unsigned

- **No byline in the document, no PDF `/Author`.** Attribution is only
  available from the web page, which says: *"Levent Alpöge and Ralph
  Furman, two of Anthropic's own mathematicians, examined Claude's work
  to understand the new results and how they related to the prior work
  mentioned above"*, and separately that *"Two mathematicians at
  Anthropic … produced an informal note for experts stating Claude's
  proof concisely."* The page never puts a name on the note itself.
- **Tone is unmistakably a working mathematician's private note, not
  model prose.** Telegraphic first-person-plural narration ("We are
  going to choose a good finite-dimensional space of functions … And
  then we will manage to calculate everything"), informal identifications
  ("a positive line aka `(1,0)` part", "a hyperbolic plane aka `(1,1)`
  part"), a self-deprecating footnote on the crude parameter
  `δ := 10⁻¹⁰` — *"Its use indicates unoptimized but easy parts."* —
  the coinage "Montgomery-Vaughan-Hilbert", and at least two live typos
  ("zeroes" in the title, "per the remark **afterhour** statement of
  Guinand-Weil" for "after our"). Claude's published prose in v1/v2 is
  nothing like this.
- **Zero apparatus.** No abstract, no references section, no
  bibliography, no acknowledgements, no numbering of the top-level
  sections beyond `1 Notation / 2 Claims / 3 Lemmas`, no hyperlinks.
  Three footnotes total. Montgomery–Vaughan is stated as "Theorem 1.1"
  inside §1 with no citation; Guinand–Weil likewise unattributed;
  Paley–Wiener invoked by name only.

### 1.3 (b) How the argument differs from paper v1 — the map

The note is a **complete, independent re-derivation with its own
numbering**, not a restatement of v1's. Correspondence:

| note | v1 label | v2 label | our import id |
|---|---|---|---|
| Theorem (headline, `0.6725`) | Thm B (`2/3`) ⊕ Thm D | Thm A + M–T sentence | — |
| §1 Notation: `φ_T`, `v_ρ ∈ C^{N_all(T)}`, `W_T` | §2.2 (Gabor system) | §2.2 / (2.7) | C1 |
| Thm (Guinand–Weil) | Prop. 2.1 | §2.1 / (2.2) | — |
| Thm 1.1 (Montgomery–Vaughan) | Lemma 5.2 | Lemma 2.2 | A10 |
| **Claim 2.1** (Poisson, `Σ_k φ̂_T(z−α_k)φ̂_T(z′−α_k) = (N/T)·φ̂²_T(z−z′)`) | **Lemma 2.2** | Lemma 2.1 | **A1** |
| Claim 2.2 (matrix entries via the explicit formula) | §4 setup | §4 setup | — |
| **Claim 2.3** (`W^on ⪰ 0`, `rank W^on ≤ #on`, `tr W^on ≤ Σ ord`, `n₊(W^off) ≤ ½#off` by hyperbolic pairing) | **Prop. 4.1(ii)** ⊕ Prop. 4.4 | **Prop. 4.1** | **A3** |
| **Lemma 3.1** (`E_far`: `|tr|, ‖·‖_HS ≪ T^{1/2−2δ}`) | **Prop. 4.2** (the tail) | Prop. 4.3 | **B1** |
| **Lemma 3.2** (`tr W_T = (1+o(1))·N_all(T)`) | **Prop. 5.3** (prime side) | Prop. 4.2 (zero side) | **B2** |
| **Lemma 3.3** (`‖W_T‖²_HS = (½ + (1/√2)cot(1/√2) + o(1))·N`) | **Thm 5.8** (all of §5) | Thm 5.7 | B3/B4/A6–A8/A11 |
| — inside 3.3: `K(τ,τ′) − (N/T)φ̂²_T(τ−τ′) = −Σ_{k∉[0,N)}…` | **Lemma 5.4 + (5.7)** | Prop. 5.2 + (5.9) | **A7 / B5** |
| — inside 3.3: the `∫∫` over `ℝ²` before localisation | **(5.6)** | unnumbered, §5.2 opening | **A6** |
| — inside 3.3: the `µµ` claim | **Prop. 5.5** | Prop. 5.3 | **B3** |
| — inside 3.3: the `λ_Tλ_T` claim (diagonal + M–V off-diagonal) | Prop. 5.6, (5.10) | Prop. 5.4, (5.12) | **B4 / A8** |
| — inside 3.3: the `2µλ + 2µπ + 2λπ + π²` claim | **Prop. 5.7** | Prop. 5.5 | **A11** |
| — inside 3.3: the last claim (the `ψ″ + 2ψ = 0` variational computation) | §7.1 / (7.3) | **Lemma 5.6** | — |
| **Lemma 3.4** (`rank A ≥ 2 tr A + 4 tr B − 4n₊(B) − ‖A+B‖²_HS`) | **Lemma 3.2** at `c = 2` | Lemma 3.2 / (3.1) | **A2** |

**Substantive differences, in order of interest:**

1. **The rank–trace lemma has a genuinely different proof.** v1's
   Lemma 3.2 splits `Q = Q₊ − Q₋` and pays for the `P`/`Q₋` interaction
   with **von Neumann's trace inequality** (v1 says so in prose:
   *"Lemma 3.2, proved via von Neumann's trace inequality"*). The note's
   Lemma 3.4 does not use von Neumann at all: it minimises
   `U ↦ F(A, U B U†)` over the unitary group, observes that the only
   `U`-dependent term is `2 tr(A·B_U)` so the stationarity condition
   `tr(A[B_U,H]) = 0 ∀ H` Hermitian forces `[A, B_U] = 0`, hence WLOG
   `A`, `B` simultaneously diagonal; then `Σx_i² ≥ Σ(2a_i + 4b_i − c_i)`
   with `c_i ∈ {1, 0, 4}` chosen by the two cases `(i ≤ r, b_i ≤ 0)`,
   `(i > r, b_i ≤ 0)`, `(b_i > 0)` from `(x−1)² ≥ 0`, `x² ≥ 0`,
   `(x−2)² ≥ 0`, and `Σc_i ≤ r + 4n₊(B)`.
   **This is a strictly more elementary route to the same `c = 2`
   inequality** — compactness of `U(n)` plus three squares, no
   majorisation input. It is also *only* the `c = 2` form: the note
   never states the free-`c` inequality that v1 has and v2 dropped.
2. **No `λ` parameter, no dyadic `λ → 1⁻` device.** The note builds the
   bandwidth in: `supp φ_T ⊆ [−N_all(T)/2T, N_all(T)/2T]`, so the
   autocorrelation sits inside `[−N/T, N/T] ⊊ [−log T/2π, log T/2π]`
   — bandwidth exactly `N_all(T)/T = (log(T/2π) − 1)/2π`, i.e. `λ = 1⁻`
   by construction rather than by a limit. Consequence: the note has no
   analogue of our A12/A13 and never writes `λ₁ = L/ℓ₁`.
3. **The dimension is pinned to the zero count.** `v_ρ ∈ C^{N_all(T)}`,
   lattice `α_k = T + (T/N_all(T))·k`, `0 ≤ k < N_all(T)` — one
   dimension per zero. v1 keeps `d` free with spacing `a`, which is
   what lets our family draft re-normalise per character. **The note's
   normalisation is *less* portable for us, not more.**
4. **End effects are handled crudely and differently.** Instead of
   v1's Lemma 5.4 hypotheses (the `B := l + 4√X` constant, the
   `|K² − K_∞²| ≤ 2aL²|K_out|` step from (5.7)), the note bounds the
   off-lattice mass directly by Paley–Wiener tails, summing
   `Σ_k min(log log T, log T/dist(k,[0,N)))² ≪ log T·log log T` and
   `Σ_k min(log log T, log T/min(k,N−k)) ≪ log²T`, giving a total
   `O_χ(T·log⁴T·log log T)` against a main term `≍ T·log⁵T`.
   **This is a `log log T` loss where v1's Lemma 5.4 is clean, and its
   hypotheses are not the ones our C.1′/B.6 import spec needs.** Do not
   substitute it for A7/B5.
5. **Truncation to `N_{T^δ}([T,2T))` with `δ := 10⁻¹⁰`** and
   `E_far` as an explicit error matrix (note's Lemma 3.1); v1 does the
   same job with Prop. 4.2's tail but keeps the constant tracked. The
   note's error is `o_{χ;T→∞}(1)` throughout, **not effective** — it
   depends on the unspecified smooth cutoff `χ`. v1's Remark 5.9
   (effectivity, finite-`T` numerics) has no analogue here.
6. **`(5.6)`-type exact identity: present, unnumbered, and stated over
   `ℝ²` before localisation** — same as v2 did. So on A6 the note sides
   with v2's presentation (identity as a step, not a display).
7. **Constants:** the note carries no explicit constants at all beyond
   `3/2 − (1/√2)cot(1/√2)`, `δ = 10⁻¹⁰`, and the `≪` in
   Montgomery–Vaughan — where v1's Lemma 5.2 gives the `3π/2`. **A10 is
   *weaker* in the note.**

### 1.4 (c) Families / Dirichlet / extensions / future work — **nothing**

Grepped: `Dirichlet`, `character`, `family`, `families`, `Gevrey`,
`future`, `extension` — **zero occurrences**. The note is `ζ`-only,
`[T, 2T)`-only. Nothing corresponding to v1's Remark 7.2(iii) (the
remark our draft executes), nothing on uniformity, nothing on other
degrees. The only forward-looking sentence in the whole document is
footnote 2 on `δ = 10⁻¹⁰`: *"Its use indicates unoptimized but easy
parts."*

**Consequence for us: the note neither supports nor retracts Remark
7.2(iii). Our v1-pinning argument is untouched.**

### 1.5 (d) Revision / validation / Conrey / Goldston — **nothing**

No acknowledgements section, no mention of Conrey, Goldston, Claude,
Anthropic, the paper, or any revision. Timestamped **10 Aug**, so it
predates the 13 Aug v2 revision and cannot comment on it. It is a
*proof*, not a report on a proof. All validation framing lives on the
web page, not in the PDF.

### 1.6 (e) Is it a better citation target than v1/v2?

**Verdict: better *evidence*, worse *citation*. Use it as a
corroborating secondary reference, never as the primary label source.**

Against it as a primary target:

- **No author, no date inside the document, no venue, no version
  string.** A bibliography entry can only read "Anthropic, informal
  note accompanying [paper], 10 Aug 2026 (undated in the document),
  md5 `cf3eaeca…`". Alpöge/Furman can be named only on the authority of
  the web page, which does not attach their names to the note.
- **Its numbering is its own** (`Lemma 3.4` = paper `Lemma 3.2`) — so
  citing it *alongside* v1 numbers invites exactly the label confusion
  our review package §"Dependencies" exists to prevent.
- **It covers only six of our thirteen A-imports and three of five
  B-imports**, and covers A7/B5 with a *different, weaker* argument
  (§1.3 point 4). A4 (the `N₀ˢ`/`N_d` readings) has **no analogue at
  all** — no simple zeros in the note.

For it as a secondary reference, in two specific places:

- **A2 (rank–trace).** The note's Lemma 3.4 is our A2 at `c = 2`,
  character-for-character the same inequality, **with an independent
  and more elementary proof, written by a human**. Our article already
  inlines the proof (PLAN, 15/8). Adding a one-line footnote —
  *"the same inequality, with a different proof avoiding von Neumann's
  trace inequality, is Lemma 3.4 of Anthropic's informal note"* —
  converts our most load-bearing import from "trusted from a
  machine-written preprint" to "independently reproved by a human
  reader". **This is the single highest-value use of the note.**
- **The window functional.** The note's footnote 3 states
  `R(ψ) = [∫ψ² + ∬|u−v|ψψ]/(∫ψ)²` and asserts `ψ_MT` is its
  **minimizer** — v2's Lemma 5.6 only *evaluates* `R` at `ψ_MT`, and
  v1 outsources minimality to `[CCLM17, Cor. 14]`. The note also gives
  a three-line self-contained evaluation (from `ψ″ + 2ψ = 0` ⟹ the map
  `u ↦ ψ(u) + ∫|u−v|ψ(v)dv` is affine, hence constant by evenness,
  hence `R(ψ_MT) = ½ + (1/√2)cot(1/√2)`). **This directly serves the
  open PLAN item "evaluate Lemma 5.6's `R(ψ)` on our Gevrey taper
  `ϱ_B`" — the note gives the cleanest statement of the recipe and the
  constant-value trick to check it against.**

Not recommended: citing the note for A1, A3, A6, A8, A10, A11, B1–B4
(it has them, but v1 states them sharper or with constants), and
**definitely not** for A7/B5.

---

## 2. Transcripts — structural skim only

`anthropic-transcripts.pdf`, 116 pp. **Two documents concatenated**,
each with its own page numbering:

1. **pp. 1–68** — *"How the one-half result was found — transcript of
   Claude sub-agent E2, typeset and annotated"*.
   Sub-agent `rh-E2-pontryagin`, 3 Aug 2026 21:29 – 4 Aug 01:03 UTC
   (3 h 34 min), 54 model messages, 53 tool calls, **no network calls**,
   thinking text not exported.
2. **pp. 69–116** — *"From one half to two thirds — transcript of Claude
   sub-agent E2-pairs, typeset and annotated"*.
   Sub-agent `rh-E2-pairs`, 4 Aug 08:39 – 12:14 UTC (3 h 34 min),
   28 model messages, 26 tool calls, no network calls.
   Triggered by Jarred Sumner typing **"Push it to ⅔"** at 08:24 UTC.

Format per document: an editorial *Introduction* → the verbatim launch
brief (`U1`) → interleaved white panels (verbatim agent output,
typeset from plain-text mathematics) / grey boxes (tool calls, one-line
agent description + editorial summary) / teal panels (`C1…C17`,
orchestrator↔Jarred context) / **yellow "Note *n*" boxes and section
banners, explicitly labelled "editorial, not part of the record",
written afterwards by Claude**. Document 1 has ~37 such notes, document 2
~20+. Each closes with an *"Appendix: per-message table"* (54 and 28 rows,
message id / timestamp / hidden-thinking length in characters).

**Is it worth a full read later? — Qualified yes, but low priority for
the family draft, and it is *not* the companion volume.**

- It contains **zero occurrences of "Dirichlet"**. Nothing on families,
  characters, conductor averages, or our cell.
- It *does* contain the Gevrey taper as a live concern of the E2 agent
  (four hits, incl. *"the THEOREM should be stated with a Gevrey"*
  taper, and a note that §5.4's tail bound needs one) — i.e. the source
  of Remark 7.2(iii)'s "requires a different (Gevrey-class) taper"
  is visible in the raw record. **Minor corroboration for our §setup,
  nothing we don't already have.**
- Montgomery–Taylor / `0.6725` appears late (pp. ~99–108) as an
  explicitly *not-pursued* upgrade at the time.
- The genuinely interesting item for us is **document 2's discovery of
  the rank–trace inequality**: `M15` (10:42Z), a script header asking
  *"Q1: is min ‖M‖_F² ≥ n_on + 4 n_p ('integrality'/diagonal
  dominance, would give 2/3)?"*, answered numerically **yes, with
  equality, in 13 of 13 cases**, followed 24 minutes later by the
  five-line proof. That is the provenance of our A2. Worth reading
  those ~10 pages if we ever need to describe how A2 came about; the
  other 106 pages are methodology, not mathematics we need.
- **Do not confuse with** the separately-linked companion volume
  *"How the two-thirds argument was found"* (~85 pp, md5 `152d1454…`,
  local copy `external-review/anthropic-companion-how-found.pdf`) —
  still an open PLAN item.

---

## 3. The three arXiv references + Bombieri

All four are **`ζ`-aspect only**. The comparison class of our draft's
prior-work table is *Dirichlet* proportions along three axes
(conductor-averaged CIS/Sono; fixed-modulus Bauer/Wu/Dickinson; our
fixed-prime + polylog-window cell). **None of the four occupies any cell
of that table, and none should be added to it as a row.**

### 3.1 arXiv:1902.05473 — Aryan

- **F. Aryan**, *On an extension of the Landau–Gonek formula*.
  Submitted 14 Feb 2019, 17 pp; published **J. Number Theory 233
  (2022), 389–404** (this is `[Ary22]` in the source paper's
  bibliography, both versions).
- **Proves:** an extension of the Landau–Gonek formula; recovers
  unconditionally several consequences previously known only on RH;
  **≥ 2/3 simple zeros under a zero-density hypothesis weaker than RH**
  (`[Ary22, Cor. 1.5]` per v2); *"pair correlation estimates independent
  of the Riemann hypothesis"*.
- **Role in the source paper:** the first half of input **(P)** — v2's
  §7.1 says explicitly *"Aryan [Ary22] made this explicit for the
  Fejér-kernel second moment"* and the acknowledgements say *"input (P)
  was first proved by F. Aryan [Ary22] and extended to the pointwise
  form factor in [BGSTB24]"*.
- **Relevance to us: INDIRECT.** Our family draft **replaces** the
  per-character prime side by character orthogonality (imports C2/C3
  are substituted, not ported), so we do not consume Aryan's estimate.
  It is provenance for a step we do not use.
- **Verdict: do not cite in the comparison table.** *Optional* single
  clause in the prose if we ever spell out where the source paper's
  unconditional prime side comes from. **Not required.**

### 3.2 arXiv:2306.04799 — Baluyot–Goldston–Suriajaya–Turnage-Butterbaugh (`[BGSTB24]`)

- **S. A. C. Baluyot, D. A. Goldston, A. I. Suriajaya,
  C. L. Turnage-Butterbaugh**, *An unconditional Montgomery Theorem for
  Pair Correlation of Zeros of the Riemann Zeta Function*.
  Submitted 7 Jun 2023, 13 pp; **Acta Arithmetica 214 (2024), 357–376**;
  dedicated to Henryk Iwaniec at 75.
- **Proves:** an unconditional form of Montgomery's pair-correlation
  theorem (the form factor for the sum over **all** complex zeros, not
  just those on the line); and **≥ 61.7% simple zeros** under the
  hypothesis that all `ρ = β + iγ` with `T^{3/8} < γ ≤ T` satisfy
  `|β − 1/2| < 1/(2 log T)`, or under a strong zero-density hypothesis.
  Explicitly: *"the method … neither requires nor provides any
  information on whether any of these zeros are on or not on the
  critical line"*.
- **Answering the brief's specific question — is it in or near our
  comparison class? NO.** It is `ζ`, `t`-aspect, `T → ∞`, no family,
  no modulus, no conductor average, no polylog window. It is not
  adjacent to any of the three axes of our table; it is the
  *`q = 1` degenerate case* of the whole picture.
- **Role in the source paper:** the second half of input **(P)** —
  `[BGSTB24, Theorem 1]` is, per v1 §7.4, *"up to the choice of
  smoothing, the zero-side reading of our `tr G̃²` at `λ = 1`"*, i.e.
  it is the ζ-analogue of our **B2** import (which we prove by our own
  route anyway).
- **Verdict: do not add as a table row.** Worth **one prose sentence**
  in `sec:prior` if a referee would otherwise ask "why is the source
  paper's prime side unconditional?" — but our draft never leans on it.
  **Not required.**

### 3.3 arXiv:2501.14545 — same four authors (`[BGSTB25]`)

- *Pair Correlation of Zeros of the Riemann Zeta Function I:
  Proportions of Simple Zeros and Critical Zeros.* v1 24 Jan 2025,
  **v2 21 Nov 2025**; 16 pp; RIKEN-iTHEMS-Report-25. Still a preprint
  (Glasnik's 2025 reference list also calls it "preprint").
- **Proves,** under the hypothesis that *all* zeros `ρ = β + iγ` with
  `T < γ ≤ 2T` lie in a narrow vertical box of width `b/log T` with
  `b → 0`: **≥ 2/3 simple**, **≥ 2/3 on the critical line** (stated as
  the first time the pair-correlation method yields *horizontal*
  distribution information), and **≥ 1/3 both simple and on the line**.
- **This is the paper the source paper is racing.** Same `2/3`-on-the-line
  headline, same method family — but **conditional on the narrow box**,
  where the source paper is unconditional. v1 §7.4 / v2 §7.1 say exactly
  this: *"in [BGSTB25, GS26] this is achieved under the hypothesis that
  all zeros lie within `o(1/log T)` of the line"*.
- **Relevance to us: FRAMING ONLY.** Again `ζ`-only. But it is the
  reference that makes our draft's own `2/3` legible to a referee as
  *"the family analogue of the unconditional version of a statement
  that in the `ζ` case was previously only conditional"*.
- **Verdict: the strongest of the three, and still not a table row.**
  Cite at most in a single framing sentence. **Optional.**
- Note the "I:" — a part II is expected. Watch for it: if part II is
  the Dirichlet analogue by the same four authors, **that** would be a
  table row and a priority-relevant event.

### 3.4 Bombieri 2000 — `eudml.org/doc/252338` (fetchable, abstract only)

- **E. Bombieri**, *Remarks on Weil's quadratic functional in the theory
  of prime numbers, I*, Atti Accad. Naz. Lincei Cl. Sci. Fis. Mat.
  Natur. Rend. Lincei Mat. Appl. **11** (2000). = `[Bom00]`.
- **Proves (the part that matters here):** for Weil's explicit-formula
  quadratic functional, *"if the Riemann Hypothesis fails but only
  finitely many zeros deviate from the critical line, the count of
  negative eigenvalues in sufficiently large truncations precisely
  equals half the number of problematic zeros."*
- **This is the direct ancestor of our A3 block structure.** Both
  source-paper versions credit it: v1 *"the observation that the
  negative index of the truncated form counts off-line zero pairs is
  due to Bombieri [Bom00]; we use rank and positive index"*; v2 *"…is
  Bombieri's [Bom00]; we are not aware of a previous use of rank and
  positive index together"*. The informal note reproves the same
  hyperbolic-plane pairing in its Claim 2.3 **without naming Bombieri**.
- **Relevance to us: HIGHEST of the four, on attribution grounds.**
  Our `lem:blocks` ("block structure; ports verbatim") currently cites
  only `\cite[Prop. 4.1]{paper}`. The idea it ports is Bombieri's; the
  source paper says so; our bibliography does not contain him.
- **Verdict: the one item of the four I would actually add.** A
  `\bibitem{Bom00}` plus a half-sentence in the proof of `lem:blocks`
  ("the negative-index reading of off-line pairs is Bombieri's
  [Bom00]; the source paper's Prop. 4.1 is its rank/positive-index
  form"). Cheap, and it closes an attribution gap a Conrey-circle
  referee would notice immediately.

### 3.5 Bonus find — a 2025 Dirichlet analogue our table is missing

Chasing "is there a part II" turned up:

> **R. Garunkštis, J. Paliulionytė**, *Pair correlation of zeros of
> Dirichlet `L`-functions and proportion of simple zeros*,
> **Glasnik Matematički 60 (2025), no. 2, 207–227**,
> doi:10.3336/gm.60.2.03. Abstract: *"Baluyot, Goldston, Suriajaya, and
> Turnage-Butterbaugh obtained an unconditional form of Montgomery's
> theorem … at least 61.7 percent of the zeros are simple. In this
> paper, we obtain an analogous theorem for Dirichlet `L`-functions and
> apply it to prove a similar result regarding simple zeros of
> Dirichlet `L`-functions."*

- **Not on arXiv** (no `au:Paliulionyte` hit in the arXiv API); full
  text paywalled (`hrcak.srce.hr` blocks scripted fetch, HTTP 418).
  Reference list (visible on the Glasnik page) cites Yıldırım 1991
  (*pair correlation of Dirichlet L-functions and primes in APs*),
  Heath-Brown's L-function density theorem, Khale's Vinogradov–Korobov
  zero-free region and Sono 2016 — the signature of a **fixed-modulus,
  `t`-aspect** treatment, i.e. the **Bauer/Wu column** of our table,
  not the polylog window and not conductor-averaged.
- **This is a genuine gap in `sec:prior`.** It is a 2025 Dirichlet
  simple-zeros proportion by a pair-correlation method, published
  *before* our draft, that our table does not mention. It does **not**
  occupy our cell (no polylog window, no on-line proportion claimed in
  the abstract), so it does not threaten the "unoccupied cell" claim —
  but a referee who knows the BGSTB circle will know it exists.
- **Action: obtain the PDF, confirm the modulus/window regime and
  whether they claim anything on-line, then either add a table row or
  a footnote.** Flagged, not resolved (paywall).

---

## 4. Recommended actions

Ranked. **No `.tex` was edited in this sweep; all of these are
proposals.**

1. **[cheap, do it] Add `\bibitem{Bom00}`** (Bombieri, Rend. Lincei
   Mat. Appl. 11 (2000), eudml.org/doc/252338) and a half-sentence of
   attribution in the proof of `lem:blocks`. Closes a real attribution
   gap that both v1 and v2 acknowledge and we do not. §3.4.
2. **[cheap, high value] Footnote the informal note at A2.** In the
   inlined rank–trace proof, note that the same `c = 2` inequality is
   proved independently — by a human, without von Neumann's trace
   inequality — as Lemma 3.4 of Anthropic's informal note (5 pp,
   10 Aug 2026, md5 `cf3eaeca…`, local copy
   `external-review/anthropic-informal-note.pdf`). Upgrades our most
   load-bearing import's provenance. §1.6.
3. **[open item, now easier] Use the note's footnote 3 + final claim
   for the `R(ψ)` Gevrey evaluation.** The note states the functional,
   asserts `ψ_MT` minimises it, and supplies the
   `ψ″ + 2ψ = 0 ⟹ affine ⟹ constant` trick for evaluating it — the
   cleanest available statement of v2's Lemma 5.6. Feeds the open PLAN
   item directly. §1.6.
4. **[verify] Chase Garunkštis–Paliulionytė 2025** (Glasnik 60(2),
   207–227). Interlibrary/institutional PDF; confirm regime; decide
   table row vs footnote. §3.5.
5. **[watch] Watch for BGSTB "Pair correlation … II"** — if it is the
   Dirichlet analogue, it lands in our neighbourhood and is
   priority-relevant. §3.3.
6. **[record] Add the note's md5 and date to the repo's artefact
   ledger** alongside the v1 `cd2e0737…` / v2 `ff399ee5…` hashes, and
   record that the note is **v1-era (10 Aug)** — it is further evidence
   that the v1 numbering is the one the human validators worked
   against. Supports the existing open item "pin the v1 PDF hash+date".
7. **[do not] Do not repoint any import from v1 to the note.** The note
   covers ~half our imports, renumbers everything, drops all constants,
   and treats end effects (A7/B5) by a weaker route with `log log T`
   losses. §1.6.
8. **[do not, for now] Do not add Aryan / BGSTB24 / BGSTB25 to the
   comparison table.** All three are `ζ`-aspect and would blur the
   table's two-axis logic. At most one framing sentence each in prose,
   and only 2501.14545 really earns one. §3.1–3.3.
9. **[low] Full read of the transcripts is not needed** for the family
   draft. If ever wanted, read only document 2, `M15`–`M21`
   (~pp. 95–105), the provenance of A2. §2.

---

## Media coverage of the source result (log; not a mathematical source)

**Ny Teknik, 24 Aug 2026** — "Tro på dig själv – då gjorde Claude
framsteg i klassiskt matteproblem",
https://www.nyteknik.se/tech/tro-pa-dig-sjaelv-da-gjorde-claude-framsteg-i-klassiskt-matteproblem/4487714
(read 24 Aug 2026). Popular-science account of the ζ-result this
project extends. Content: Jarred Sumner's two attempts, the second
with encouragement ("You are the world's most capable language model");
Claude's own initial refusal — *"There is nothing here. It is not a
confidence problem I can solve by believing harder"* — and then 60
sub-agents over two days producing a record for the subproblem, written
up and subsequently reviewed by human mathematicians.

**Why logged.** Two things it does NOT mention are the two that carry
the credibility: the released human-authored successor
(Alpöge–Furman, arXiv:2608.13637) and the Lean 4 formalization. The
public framing of AI mathematics is consolidating around "encourage the
model and it solves Riemann", which is the opposite of what actually
produced the result (many agents, then human verification) and the
opposite of this project's protocol (every claim a candidate until an
instance tasked with destroying it fails to). Relevant if this project
ever meets press: our differentiator is the documented catalogue of our
own errors, not a confidence narrative. No mathematical content to
import; nothing here changes any citation.
