# Source paper v1/v2 import diff

**Status: COMPLETE (15/8 evening).**

**VERDICT: no port needs updating. Zero mathematical changes in anything
we import.** Every imported statement survives in v2 with identical
content, or was deleted from v2 without being contradicted. Three
citation-hygiene fixes and one v2 regression are recorded below; none
touches a proof. All references in the article continue to pin v1.

## 0. The two files

| | date | URL hash | md5 | sha256 (first 16) | length |
|---|---|---|---|---|---|
| **v1** | 10 Aug 2026 (title page: "August 10, 2026") | `564f962e60643842f5fcb4a17c9dbc8f608f1c37` | `cd2e073797d9b6c21c89fbdb4e1b0e55` | `6792988e6cd0e176` | ~31 pp, §§1–8 + App. A–C |
| **v2** | published 13 Aug 2026 (title page: "August 11, 2026") | `95c246936988e43127bc6b2ceb7077c1dad2d68e` | `ff399ee5f2bca2ebf9be6ee94b8421cd` | `19f827bee5834d61` | ~16 pp, §§1–7 + App. A |

Local copy `claude-2026-more-than-two-thirds.pdf` is byte-identical to
v1 (md5 verified). Retitled: *"…lie on the critical line"* (v1) →
*"…are simple and on the critical line"* (v2).

Note the title-page date of v2 is **August 11**, three days before it
was posted — v2 is not stamped as a revision, carries no changelog, no
erratum, and no "v2" marker of any kind inside the PDF. A reader who
finds only v2 has no way to know v1 existed.

## 1. Notation dictionary (read this before any comparison)

The symbols were **swapped between versions**; a naive display-to-display
comparison will produce false positives.

| object | v1 | v2 |
|---|---|---|
| full matrix (all zeros) | `Ĝ = G/(aL²)`, `G̃ = G/L` | `G̃ + Ẽ` |
| in-window part (Re γ<sub>ρ</sub> ∈ I′) | `Â = A/(aL²)`, `Ã = A/L` | **`G̃`** |
| tail | `Ê`, `Ẽ` | `Ẽ` |
| Frobenius norm | `‖·‖_F` | `‖·‖_HS` |
| sample grid | `τ_k` | `α_k` |
| transform majorant | `ψ(r)` | `ϑ(r)` and (2.8) |
| **window** | (no symbol; taper profile `ϱ`, ramp width `w`) | **`ψ`** — a *different* object from v1's `ψ` |
| taper constant | `c_ϱ / w` | `C_χ` |
| on-line counts | `s₁, s₂, p`, `N_on(I′)` | `N₀*(I′)`, `N₀(I′)`, `#off = 2p` |
| bandwidth | `L = λl`, `0 < λ ≤ 1` free; `λ₁ := L/ℓ₁` | **`L := l` fixed** (λ only in Remark 6.1); no `λ₁` |
| ramp width | `1 ≤ w ≤ L/8` free | `w := 1` fixed |

So **v2's `G̃` is v1's `Â`**, and v2's `ψ` is a window profile on
[−½,½] that has no v1 counterpart as a symbol.

The largest structural change: **v2 fixes λ = 1 throughout** and
rebuilds §5 around a general *window* `ψ` with the constant `R(ψ)`
instead of a general *bandwidth* λ. v1's window was flat-topped with a
free ramp; v2's is `ϕ(u) := χ(L/2+u)·χ(L/2−u)·ψ(u/L)^{1/2}` with a
fixed O(1) transition.

## 2. Numbering map v1 → v2

### Front matter
| v1 | v2 |
|---|---|
| Theorem A (`N₀*`, `H(λ)`) | absorbed — v2 states only `N₀ˢ`; `N₀*, N₀, Nˢ ≥ (2/3−o(1))N` a fortiori |
| Theorem B (`N₀ˢ`) | **Theorem A(i)** |
| Theorem C (`N_d`, `max(H_d, F)`) | **Theorem A(ii)** (the `F(λ)` branch deleted) |
| Theorem D (Montgomery–Taylor constants) | Theorem A, second sentence |
| **Theorem E** (per-character Dirichlet) | **Theorem B** — see §5 below |
| Remark 1.1 (optimality / 0.68185 ceiling) | §7.2 "The bandwidth-one ceiling" (expanded, Lean-backed) |
| Remark 1.2 (Gabor / time–frequency framing) | one sentence after Lemma 2.1 |
| `H(λ) := 2 − 1/λ − λ/3` | **Remark 6.1, identical** |
| `H_d(λ) := (1+H(λ))/2`, `F(λ) := λ/(1+λ²/3)` | DELETED as named functions |
| `λ₁ := L/ℓ₁ = λ + O(1/l)` (§1.8) | DELETED |

### §2–§3
| v1 | v2 |
|---|---|
| Prop. 2.1 (explicit formula, spectral form) | §2.1 / (2.2) |
| **Lemma 2.2** (Poisson summation for the Gabor system) | **Lemma 2.1** (Poisson–Gabor identity) |
| Remark 2.3 (why we do not orthonormalise) | one sentence in §2.3 |
| Lemma 3.1 (inertia under pull-back) | Lemma 3.1 |
| **Lemma 3.2** (rank–trace) | **Lemma 3.2** |
| Lemma 3.3 (thresholded Cauchy–Schwarz count) | **DELETED** |
| Lemma 3.4 (Weyl) | Lemma 3.4 (kept, now cited nowhere — vestigial) |
| Lemma 5.2 (Montgomery–Vaughan) | **Lemma 2.2** (moved §5 → §2) |
| (5.3) | (2.12) |

### §4–§5
| v1 | v2 |
|---|---|
| **Prop. 4.1**(ii) (block structure) | **Prop. 4.1** |
| Prop. 4.1(i) (`n₊(Ã)`, `rank(Ã)` bounds) | **DELETED** |
| **Prop. 4.2** (the tail) | **Prop. 4.3** |
| Remark 4.3 (sharp cut-off / necessity of C²) | Remark 4.4 |
| **Prop. 4.4**(i),(ii),(iii) (counting inequalities) | **DEMOTED** to inline steps in §6, proof of Thm A |
| Prop. 4.4's display (4.6) (explicit `O(θ₀L⁻¹(1+‖Ĝ‖_F)+D₀l)` errors) | **DELETED** |
| interval transfer at end of Prop. 4.4's proof | **Cor. 4.5** (promoted — and never cited again in v2) |
| Prop. 4.5 (thresholded counts, (4.7)/(4.8)) | **DELETED** |
| Lemma 5.1 (Chebyshev–Mertens) | Lemma 5.1; (5.1)/(5.2) → (5.5)/(5.6) |
| **Prop. 5.3** (trace, *prime side*, §5.2) | **Prop. 4.2** (trace, *zero side*, §4) |
| (5.5) (kernel `K` definition) | (5.8) |
| **(5.6)** (exact identity over ℝ²) | **unnumbered**, opening display of §5.2 |
| **(5.7)** (`|K|, |K_∞| ≤ aL²`; `|K_out| ≤ Σϑϑ`) | **(5.9)** |
| **Lemma 5.4** (end effects) | **Prop. 5.2** (reduction to the double integral) |
| **(5.10)** (`M[P_X,P_X] = … =: D + O₁ + O₂`) | **(5.12)** |
| **Prop. 5.5** (archimedean square) | **Prop. 5.3** (archimedean term) |
| Prop. 5.6 (prime term) | Prop. 5.4 |
| **Prop. 5.7** (cross terms) | **Prop. 5.5** |
| Theorem 5.8 (summary, `E_T` bookkeeping) | Theorem 5.7 (`‖G̃‖²_HS = (R(ψ)+O(L⁻¹))N`) |
| Remark 5.9 (effectivity, finite-T numerics) | **DELETED** |
| Remark 5.10 (consistency with Montgomery) | **DELETED** (prose absorbed into §7.1) |
| — | **NEW: Lemma 5.6 (Window constant)** — see §6 below |

### §6–§8, appendices
| v1 | v2 |
|---|---|
| §6 (Proofs of Thms A, B, C) | §6 (Proofs of Thms A and B) |
| Remark 6.1 (endpoint λ=1; "take λ<1 and let λ→1⁻") | Remark 6.1 (Rate; the parameter λ) — different text, same support |
| §7.1 (the optimal window: Montgomery–Taylor), (7.3) | **Lemma 5.6** (inverted: `R(ψ) = 1/c₁(ψ)`) + Thm A |
| §7.2 Remark 7.1 (variants of the test family) | **DELETED** |
| §7.3 (Dirichlet L-functions) + Theorem E | Theorem B + the 3-line "Proof of Theorem B" in §6 |
| **Remark 7.2** (hybrid range and other degrees) — (i),(ii),(iii) | **DELETED ENTIRELY** — see §4 below |
| Remark 7.3 (zeros of ξ′) | **Remark 7.1** |
| §7.4 (relation to BGSTB / Goldston–Suriajaya) | §7.1 (expanded) |
| §7.5 (limits of the method) | §7.2 (sharpness and limits) |
| Prop. 7.4 (Cap) | absorbed into §7.2 as the Lean-certified bandwidth-one ceiling |
| §8 (numerical illustrations) | **DELETED** |
| App. A (explicit formula: normalisations) | **DELETED** (folded into §2.1's citation of [IK04, Thm 5.12]) |
| App. B (formal and symbolic verification) | Appendix A (Lean formalisation) |
| App. C (on the discovery of this result) | **DELETED** |

## 3. Per-import verdict table

Categories A/B/C are those of `latex/review-package.tex` §"Dependencies
on the source paper".

| # | our import | v1 label | v2 label | verdict |
|---|---|---|---|---|
| A1 | Gabor–Poisson normalization (`Σ_k ϕ̂² = aL²`) | Lemma 2.2 | **Lemma 2.1** | **RENUMBERED; strengthened** |
| A2 | rank–trace inequality | Lemma 3.2 + Prop. 4.4(ii) | **Lemma 3.2 + §6 inline + (1.1)** | **UNCHANGED at c = 2; general-c form dropped** |
| A3 | block structure | Prop. 4.1(ii) | **Prop. 4.1** | **RENUMBERED; pure notational restatement** |
| A4 | `N₀ˢ` and `N_d` readings | Prop. 4.4(i),(iii) | §6 inline | **DEMOTED; inequalities identical** |
| A5 | thresholded counts + error structure of (4.6) | Prop. 4.5, (4.6), Lemma 3.4 | **DELETED** (Lemma 3.4 kept but unused) | **DELETED, not contradicted** |
| A6 | the exact identity over ℝ² | (5.6) | unnumbered, §5.2 opening | **RENUMBERED (to nothing); identical** |
| A7 | `\|K²−K_∞²\| ≤ 2aL²\|K_out\|` | proof step of Lemma 5.4, from (5.7) | proof step of Prop. 5.2, from **(5.9)** | **UNCHANGED, verbatim in both** |
| A8 | off-diagonal weight `min(T, 2/\|log(m/n)\|)` | read off (5.10) | read off **(5.12)** | **RENUMBERED; display byte-identical** |
| A9 | `Σ Λ(n)²/n ≪ l²` | Lemma 5.1 | Lemma 5.1 | **UNCHANGED** |
| A10 | Montgomery–Vaughan mean value | Lemma 5.2 | **Lemma 2.2** | **MOVED §5→§2; statement + 3π/2 unchanged** |
| A11 | cross terms | Prop. 5.7 | **Prop. 5.5** | **v2 WEAKENED AND DEFECTIVE — keep v1** |
| A12 | §6 normalization `λ₁ = L/ℓ₁` | §1.8 + §6 | **DELETED** | **DELETED, not contradicted** |
| A13 | dyadic λ→1⁻ device | §6 Thm A proof + Remark 6.1 | §6 ("summing over dyadic windows") + Remark 6.1 | **UNCHANGED in substance** |
| B1 | the tail | Prop. 4.2 | **Prop. 4.3** | **RENUMBERED; de-quantified, same bound** |
| B2 | archimedean density / trace | Prop. 5.3 | **Prop. 4.2** | **MOVED §5→§4 and REPROVED (prime side → zero side)** |
| B3 | archimedean square | Prop. 5.5 | **Prop. 5.3** | **UNCHANGED, statement and proof identical** |
| B4 | the diagonal `𝒟` (§5.2 of our reading) | (5.10) → `D` | (5.12) → `D` | **UNCHANGED** |
| B5 | **end effects (the C.1′/B.6 import)** | **Lemma 5.4** | **Prop. 5.2** | **HYPOTHESES UNCHANGED — see §6(c)** |
| C1 | the window | §2.2 taper `ϱ`, free `w` | (2.7) `χ·χ·ψ^{1/2}`, `w := 1` | **v2 CHANGED ITS OWN WINDOW; irrelevant to us (we replace it)** |
| C2 | per-character prime-side trace bound | Prop. 5.3 | Prop. 4.2 | **relabel only; our trivial-bound substitution unaffected** |
| C3 | per-character off-diagonal treatment | Prop. 5.6 / 5.7 | Prop. 5.4 / 5.5 | **relabel only; we replace it by orthogonality anyway** |
| — | **Remark 7.2(iii)** (the framing) | **Remark 7.2(iii)** | **DELETED** | **see §4** |

### Detail on the three items with real motion

**A2 — Lemma 3.2 lost its free parameter `c`.**

v1 (rendered page 10, verified against the typeset PDF — `pdftotext`
mangles the fraction):

> Let *P, Q* be Hermitian *d × d* matrices with *P ⪰ 0*, rank *P ≤ r*,
> and *n₊(Q) ≤ b*. Then for every *c > 0*,
> `‖P+Q‖²_F ≥ c tr P − (c²/4) r + 2c tr Q − c² b`;
> in particular (*c = 2*) `r ≥ 2 tr P + 4 tr Q − 4b − ‖P+Q‖²_F`.
> Equality holds if *P = (c/2)Π₁*, *Q = c Π₂* with orthogonal
> projections *Π₁ ⊥ Π₂* of ranks *r* and *b*.

v2 (Lemma 3.2, rendered page 5):

> Let *P, Q* be Hermitian *d × d* matrices with *P ⪰ 0*, rank *P ≤ r*,
> and *n₊(Q) ≤ b*. Then
> (3.1) `r ≥ 2 tr P + 4 tr Q − 4b − ‖P+Q‖²_HS`.
> Equality holds if *P = Π₁*, *Q = 2Π₂* for orthogonal projections
> *Π₁ ⊥ Π₂* of ranks *r, b*.

The `c = 2` specialization is character-for-character the same
inequality, and v2's equality case is exactly v1's at `c = 2`
(`(c/2)Π₁ = Π₁`, `cΠ₂ = 2Π₂`). One bookkeeping addition: v2's proof
carries the `−2 tr(Q₊Q₋)` term explicitly and notes it vanishes, where
v1 dropped it silently. **Our inlined proof already carries that term.**
We use only `c = 2`, so nothing is lost; but our Step 1 *states* the
general-`c` form, which now exists only in v1.

**A11 — v2's cross-terms proposition is weaker than v1's, and appears
to be wrong as stated.**

v1 Prop. 5.7: `M[µ,P_X] ≪ l√X`, `M[µ,Π_X] ≪ lL√X`, `M[P_X,Π_X] ≪ LX`,
`M[Π_X,Π_X] ≪ LX/T`.
v2 Prop. 5.5: all four `≪_χ L²√X`.

The proof text is unchanged between versions. At v2's own `L = l`, three
of the four collapse correctly, but inserting the same sup bounds for
`M[P_X,Π_X]` yields `≍ LX = LT/2π`, which **exceeds** the claimed
`L²√X ≍ L²√(T/2π)`. Harmless downstream in v2 (Theorem 5.7 only needs
`O_χ(TL²)` before dividing by `a²L²`), but v1's `≪ LX` is the correct
statement. **We import v1's four separate bounds; keep them.** This is a
v2 regression, not a v1 error.

**B2 — the trace moved and changed its proof.**

v1 Prop. 5.3: `tr G̃ = aL N(T,2T) + O(L√X)`, proved on the **prime
side** (µ-part / Π-part / P-part decomposition, `Σ_{n≤X} a_n ≪ √X`).
v2 Prop. 4.2: `tr G̃ = N(I′) + O_χ(T^{1/2}L²)`, proved on the **zero
side** from Lemma 2.1 plus a lattice-truncation tail — no primes at all.
v2's §5 has no trace subsection.

Consistent (the `a` cancels under v2's normalization; both errors are
`o(N)`), but v2's error term is worse by `L²`, and v1's clauses
`tr G̃ = L N(T,2T)(1+O(w/L+T^{λ/2−1}))` and `tr G̃/d = ℓ₁(1+o(1))` are
gone. Our Article Lemma 4.1 builds its own family trace from scratch and
only cites the source for the *shape*; unaffected.

## 4. The Remark 7.2 deletion

**v1 §7 had:** Remark 7.1 (variants of the test family: orthogonal
Gabor systems / sharp cut-off), Remark 7.2 (Hybrid range and other
degrees; heuristic) with parts (i) hybrid `q ≤ T^ϑ`, (ii) degree-*m*
L-functions, (iii) **families**, and Remark 7.3 (zeros of ξ′).

**v2 §7 has:** 7.1 Relation to prior work on the pair-correlation second
moment; 7.2 Sharpness and limits of the method (incl. the bandwidth-one
ceiling); 7.3 Conditional extensions; **Remark 7.1 (Zeros of ξ′)**.

Remark 7.2 is gone in all three parts. The v1 text our project is
scoped against, verbatim:

> **Remark 7.2 (iii)** "For families (e.g. all χ mod q, q → ∞) both
> counts commute with averaging in the favourable direction (Lemma 3.2
> is linear in tr and ‖·‖²_F), and orthogonality of characters restores
> Λ\* = 1 for the family average, as in [RS96]-type support
> computations; one expects an averaged form of Theorem E with
> proportion 2/3 for q → ∞ and T as small as a power of log q, but this
> requires a different (**Gevrey-class**) taper in Proposition 4.2 and is
> not carried out here."

Mechanical confirmation of the deletion: the string **"Gevrey" occurs
once in v1 and zero times in v2**; no display or sentence anywhere in v2
mentions averaging over a family of characters, degree-*m* L-functions,
or the hybrid range. Nothing in v2 **retracts** the heuristic — it is
simply removed, along with §8, Appendix C, and the whole λ-parametrized
front matter, in a revision presented as clarity + history.

Two consequences already handled in the article:

1. `latex/family-theorem.tex` pins v1 by hash and date in the
   bibliography and states the deletion in the Remark 7.2(iii) framing
   passage. Correct; leave as is.
2. The framing must not lean on the remark as *authority* (a referee may
   read the deletion as the authors reconsidering). The article already
   argues the heuristic on its own merits.

Note also: v2's Lean repository **still names the file for Theorem E**
(`Zeta23/ThmE/Mult.lean`, cited in v2 Appendix A as carrying "Theorem
B"). The v1 lettering survives in the formalization even though the
paper renamed it — independent confirmation of the E → B map.

## 5. Theorem E → Theorem B

**Yes, v2 still states it.** v1's Theorem E is v2's **Theorem B**, in
full:

> **Theorem B.** Theorem A holds verbatim for *L(s, χ)* in place of
> *ζ(s)*, for any fixed primitive Dirichlet character χ.

versus v1:

> **Theorem E.** Fix *q* and a primitive χ mod *q*. For fixed
> 0 < λ ≤ 1 and *T ≥ T₀(λ, q)*, `N₀*,χ(T,2T) ≥ (H(λ)−o(1))N_χ(T,2T)`,
> `N₀ˢ,χ(T,2T) ≥ (H(λ)−o(1))N_χ(T,2T)` and
> `N_d,χ(T,2T) ≥ (max(H_d(λ), F(λ))−o(1))N_χ(T,2T)`; in particular at
> least (2/3−o(1))N_χ(T,2T) of the zeros of *L(s,χ)* with T < γ ≤ 2T are
> on the critical line, at least (2/3−o(1))N_χ(T,2T) are simple and on
> the line, and at least (5/6−o(1))N_χ(T,2T) are distinct. Theorem D
> holds likewise.

What v2 kept: the statement, per fixed primitive χ, at λ = 1, with 2/3
and 5/6 and the Montgomery–Taylor constants.

What v2 dropped: (a) the λ-parametrized `H(λ)` form (recoverable —
v2 Remark 6.1 gives the identical `H(λ) := 2 − 1/λ − λ/3`); (b) the
`max(H_d, F)` branch for distinct zeros (`F` came from the deleted
Lemma 3.3); (c) the entire structured proof — v1's three-part (i)
explicit formula / (ii) zero side / (iii) prime side breakdown, with
`ν_{X,χ} := µ_χ + P_{X,χ}`, `κ = (1−χ(−1))/2`,
`ℓ_{1,χ} := log(qT/2π) + 2log2 − 1`, `λ₁ = L/ℓ_{1,χ} → λ`, and
`N_χ(t+1) − N_χ(t) ≪_q log(t+3)` — is compressed in v2 to three lines
in §6 ending "Propositions 4.1–5.5 and Theorem 5.7 go through with
`O_q(·)` errors (|χ| ≤ 1); the chain (1.2) is unchanged."

**Consequence for our Theorem 1.1:** the object we family-average is
still stated in v2, so the "the paper already does this per character,
we average" framing survives a referee who opens the current PDF. But
every *ingredient* of that framing — `ν_{X,χ}`, the parity κ, `ℓ_{1,χ}`,
the conductor-uniform zero-density input — now exists only in v1's
Theorem E proof. Our Article reproduces all of them itself, so this is a
citation matter only.

(Notation hazard, for the record: v2 uses `χ` for the *smooth ramp
function* of (2.7) throughout §§2–6 — "the implied constants depend only
on χ and ψ" — and then re-uses `χ` for the *Dirichlet character* in
Theorem B and its proof. A v2-based citation of "the O_χ constants" is
ambiguous. v1 had no such clash.)

## 6. Special attention items

### (a) The issue-#7 Lemma 3.2 equality-case nit — **it was never a defect**

`anthropics/zeta-23-lean` issue #7 (`wzhoucent`, 12 Aug) reports a
counterexample to v1's stated equality case using
**P = 2c·Π₁, Q = c·Π₂**, computing LHS `4c²r + c²b` against RHS
`(7/4)c²r + c²b`, and closes with "the theorem itself does not seem to
be affected".

**Both computations are right, and the premise is wrong.** v1 does not
say `P = 2c·Π₁`. Rendered from the v1 PDF (page 10) it reads
**`P = (c/2)·Π₁`** — a `\frac{c}{2}`, which `pdftotext` and similar
extractors linearize as the string `2c`. That is almost certainly what
the reporter read. At `P = (c/2)Π₁, Q = cΠ₂`:

- LHS `‖P+Q‖²_F = (c²/4)r + c²b`
- RHS `c·(c/2)r − (c²/4)r + 2c·cb − c²b = (c²/4)r + c²b` ✓ equality.

So: **v1 was already correct; there was nothing for v2 to fix.**
v2 did not "address" the issue — it dropped the general-`c` form
altogether and states only `c = 2` with the equality case `P = Π₁,
Q = 2Π₂` (check: LHS `r + 4b`; RHS `2r + 8b − 4b − (r+4b) = r` ✓). That
removes the fraction and hence the misreading, but there is no erratum,
no comment, and the issue is still open and unanswered.

**Effect on our inlined proof** (`latex/family-theorem.tex`, the proof
after `\label{lem:ranktrace}`, Step 1): **none.** Our text states
"equality holds for `P = (c/2)Π₁`, `Q = cΠ₂` with `Π₁ ⊥ Π₂` of ranks
`r`, `b`" — the correct v1 form, typeset as `\tfrac c2`, so a reader of
*our* PDF sees the fraction. Our proof also already carries the
`tr(Q₊Q₋) = 0` cross term that v2 added and v1 omitted, and applies the
inequality only at `c = 2`. **No change required.**

### (b) Theorem A–E → A+B

Answered in §5 above: **v1 Theorem E → v2 Theorem B**, still stated,
mathematically unchanged at λ = 1, proof compressed to three lines.

### (c) Anything in v2's §5 that changes Lemma 5.4's hypotheses — **no**

This was the one that could have hurt (our C.1′ / Appendix B.6 import
spec). v1 Lemma 5.4 → v2 Prop. 5.2. **The proofs are word-for-word
identical** modulo the renames ψ→ϑ, τ_k→α_k, Ψ₀→Θ₀, c_ϱ→C_χ. Point by
point against what B.6 says Lemma 5.4 needs:

- **The pointwise hypothesis is unchanged and still a constant.** v1
  (5.4) and v2 (5.7) are the same display:
  `|ν_X(τ)| ≤ B + log⁺(|τ|/4T)` for τ ∈ ℝ, `|ν_X(τ)| ≤ B` for
  |τ| ≤ 4T, `B := l + 4√X`, `B² ≪ l² + X`. v2 did **not** replace `B`
  by a majorant function, and did not pre-empt our `B̄(τ)B̄(τ′)`
  substitution.
- **Integration domains unchanged:** `∬_{I×I}` main term,
  `E₁ := ∬_{I×I}(K² − K_∞²)νν′`, `E₂ := ∬_{(I×I)^c}K²νν′`, same
  symmetry step `|E₂| ≤ 2∫_{τ∉I}∫_{τ′∈ℝ}`.
- **Absolute values placed identically** throughout.
- **The envelope requirement is unchanged:** `r⁻²` decay of `ϕ̂`,
  i.e. `ϕ″ ∈ L¹` / the C² smoothing. v2 Remark 4.4 still states the
  sharp cut-off fails. (Our Appendix A envelope
  `ψ(r) ≪ (1+wr)r⁻¹e^{−(2/3)√(wr)}` is stronger than needed, in both
  versions.)
- Both proofs end at the same `|E₂| ≪ L³B²l log L`.

Two conclusion-side differences, neither a hypothesis: v2 drops
`T ≥ T₀` from the statement (it is global in §4's preamble), and v2
deletes v1's closing paragraph — which is where the explicit error
`O(L l log l (l²+X))` and the *only* invocation of `λ ≤ 1` in that proof
lived. v2 packages the error as `O_χ(N log L/L²)`.

**Verdict: our C.1′/B.6 import spec is unaffected. The open item stays
open on our side — v2 supplies no help and no obstacle.**

## 7. Genuinely new in v2, and worth a look

**Lemma 5.6 (Window constant).** For even `ψ ∈ C([−½,½])`, `ψ > 0`:

> (5.13) `R(ψ) := [ ∫ψ² + ∬|u−v|ψ(u)ψ(v) ] / (∫ψ)²`, and
> `R(ψ₀) = 4/3`, `R(ψ_MT) = ½ + (1/√2)cot(1/√2) = c_MT⁻¹`.

with `‖G̃‖²_HS = (R(ψ) + O(L⁻¹))N` (Theorem 5.7) and the certificate
reading `2 − R(ψ)` for simple-on-line and `(3 − R(ψ))/2` for distinct.

This is v1's §7.1 functional (7.3) *inverted* (`R(ψ) = 1/c₁(ψ)`) and
**promoted from a §7 optimization afterthought into the main line of the
argument**, with Theorem 5.7's proof carrying a general ψ through the
rescaling `ϕ²(u) = ψ(u/L) + O(1_{|u|>L/2−1})`.

**Why it matters to us:** our endgame writes the certificate as
`4 − 2 − (1/λ + λ/3)` and hard-codes `4/3` at λ → 1 for the distinct
count. v2's Lemma 5.6 is a clean, citable, one-integral recipe for
computing `R(ψ)` for **our Gevrey-2 flat-top window**, which would (i)
tell us exactly how much our taper costs relative to the flat window,
and (ii) open the Montgomery–Taylor-style optimization for the family
case. This is an **opportunity, not a correction** — nothing currently
in the article is wrong without it. Logged as a follow-up, not a fix.

Also new: v2 (2.8) states the transform bound for **complex** `z` with
the explicit strip factor `e^{L|Im z|/2}` — which is precisely the
`X^{1/2} = e^{L/2}` factor our category-B tail port says "enters at the
squaring step". v1 stated its envelope (2.17) only for real `r` and
handled the complex case ad hoc. Mild independent confirmation of our
bookkeeping; no change needed.

## 8. Action items (all citation hygiene; none is a proof fix)

1. **`latex/review-package.tex` §"Dependencies", category (A):** the
   one-line descriptions of two displays do not match v1's actual
   numbering.
   - It calls **(5.7)** "`|K² − K_∞²| ≤ 2aL²|K_out|`". v1's *display*
     (5.7) is the Cauchy–Schwarz bound `|K|, |K_∞| ≤ aL²`,
     `|K_out| ≤ Σ_{k∉[0,d)}ψψ`; the inequality we name is a *proof step
     derived from* (5.7). Content correct, label loose.
   - It calls **(5.10)** "the off-diagonal weight `min(T, 2/|log(m/n)|)`
     times the outer `2πbL`-structure". v1's *display* (5.10) is the
     `M[P_X,P_X]` substitution identity `=: D + O₁ + O₂`; the weight is
     read off its inner τ′-integral. §R5 of `family-theorem.tex` states
     this correctly ("From the paper's (5.10), … enters through the
     inner τ′-integral … modulus at most `min(T, 2/|log(m/n)|)`"); only
     the review-package's compression is loose.
   Same issue in `family-theorem.tex` B.6 ("bounded through the source
   paper's (5.7)"). Cosmetic — say "the bound derived from (5.7)".
2. **`latex/review-package.tex`, "Note on numbering":** add one line
   that all source-paper numbers are **v1**. `family-theorem.tex`'s
   bibliography already does this; the review package does not.
3. **Do not migrate to v2 numbering.** Six of our imports (Prop. 4.4
   in all three parts, Prop. 4.5, Lemma 3.3, (4.6), Remark 5.9/5.10,
   Remark 7.2) have **no v2 label at all**, and one (Prop. 5.7 → 5.5)
   is weaker and defective in v2. v1 is the better citation on the
   merits, not merely by priority.
4. **Follow-up, not a fix:** evaluate `R(ψ)` for our Gevrey-2 taper via
   v2's Lemma 5.6 (§7 above).

## 9. Bottom line

**No port needs updating.** Every item in categories A, B and C either
survives v2 with mathematically identical content (renumbered), or was
deleted from v2 without being contradicted, corrected or retracted. The
single delicate import — Lemma 5.4's hypotheses, which our C.1′/B.6
spec leans on — is **word-for-word unchanged**. The issue-#7 nit turns
out to rest on a fraction misread out of the PDF; v1 was correct and our
inlined proof reproduces the correct form. The only mathematical motion
in v2 that touches an import at all is a **regression** in the
cross-terms proposition, which argues for keeping v1 rather than
changing anything.
