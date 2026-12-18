# Reverse audit — did the weekend's review-driven edits make the document worse?

**Object:** `latex/family-theorem.tex` and its mirror `latex/review-package.tex`
at v1.8-draft. The audit was begun against the then-uncommitted application of
`granskning_dirichlet_L_projektet_v7.pdf`; that application was committed during
the audit as `b973bbf` (+ `5d2f276`, build id only), so "working tree" below
means `b973bbf`. Where a verdict differs between `8ee0213` (v6 state) and
`b973bbf` (v7 state), both are given. Every finding was re-checked against
`b973bbf`.

**Question (the reverse of the usual one):** every one of the ~30 edits made on
15–16 August moved the document toward more hedging, more declared gaps, more
restricted claims. Two failure modes are hunted with equal energy:
**(A) over-hedging** — declaring open what is established, or restricting a claim
further than the mathematics requires; **(B) introduced errors** — a review's
recommendation was itself wrong and was adopted.

**Method.** `git log`/`git diff` over the commits `8ea2bb7 … b973bbf`; every
number re-derived from the article's own definitions in
`/private/tmp/.../recompute.py` and `r2.py`; every source-paper claim checked
against the **pinned v1** (`claude-2026-more-than-two-thirds.pdf`, text
extraction), not against memory of it; every "exists in the repo?" question
answered by direct search of the working documents.

**No `.tex` file was edited.** All corrections below are proposals.

**Headline.** 34 applied changes audited, plus 2 review items that were flagged
and left unapplied — 36 rows. **23 are cleanly JUSTIFIED.** Six carry an
**over-hedge**: (G3) in full (F2), (G1)'s risk description (F3), Lemma 4.4's
scope reason (F4), the use made of the ramp-width finding (F2), the "import
status" note on Lemma 4.3 (F2), and the abstract's smoothness class (F9). Six
carry an **error**: the piecewise envelope (F6), four optimistic roundings (F7),
the missing `log X` in case (i) (F10), and the acyclicity retraction (F1) — the
one fabricated open item, since reverted at `b973bbf`. The single largest
finding is that **(G3), the newest declared proof obligation, rests on three
statements about the source paper that are all incorrect**, including a
mis-citation of the section being imported.

---

## 1. Table of audited changes

Legend: **J** = justified, **OH** = over-hedged, **W** = wrong, **J/OH** =
correct decision, wrong stated reason.

| # | Commit | Change | Demanded by | Verdict |
|---|---|---|---|---|
| 1 | `8ea2bb7` | Explicit rate `8π/log q` inserted for Lemma 4.4's `(log qX)³` term | internal (Opus batch) | **W** — superseded by #2 |
| 2 | `8d0f1d4` | Rate corrected to `O((log q)^{-ε₀})`, `8π/log q` only at `ε₀=1` | v3 §7 | **J** — verified: `(log qX)³/(Tl) ≈ 8(log q)^{-ε₀}` |
| 3 | `8d0f1d4` | Piecewise Gevrey envelope: `ψ := ‖φ‖₁` for `\|r\| ≤ 1`, Gevrey for `\|r\| > 1` | v3 §6 | **W** — see **F6** |
| 4 | `8d0f1d4` | Lemma-5.4 matching declared as Part I's remaining analytic gap; status harmonised | v3 §4, v5 §2 | **J** (the declaration); **OH** in its risk description — see **F3** |
| 5 | `8d0f1d4` | Lean statistics made consistent (70 declarations, 69 closed, 1 intentional `sorry`) | v3 §8 | **J** |
| 6 | `8d0f1d4` | Explicit dependency chain `source (5.10) → (R5) → Lemma 4.4` written into (R5) | v3 §13.5 | **J** — and it is what later makes the graph acyclic (**F1**) |
| 7 | `8d0f1d4` | Dickinson footnote; v1 pinned with SHA-256 | v3 §9, §10 | **J** |
| 8 | `a2c44dc` | Abstract: "prime side is closed" → "complete modulo an explicit end-effect matching step" | v5 §3 | **J** |
| 9 | `a2c44dc` | "what remains is the meta-gap" → analytic **and** meta | v5 §3 | **J** |
| 10 | `a2c44dc` | §6 opening: both weights (ratio weight **and** same-sign `2/log(mn)`) | v5 §3 | **J** — the same-sign frequency is `(mn)^{iτ}`, verified against v1 (5.10) |
| 11 | `a2c44dc` | Theorem → "Main Claim" relabel **declined**, deferred with a conditional box | v5 §3 | **J** (a refused hedge — correctly refused) |
| 12 | `2e257ff` | `D₀ ≍ l²` statement correction (was `√D₀`); Appendix A.1 exponent `e^{-2/(9t)}` | internal | **J** — `D₀ = (3λ/8)²(1+ε₀/4)²l²` is used consistently downstream |
| 13 | `4653890` | **Lemma 4.4 scope restricted to `X < q/2`**; uniformity over `T ≥ 1` withdrawn | boundary audit I2 | **OH / J-with-wrong-reason** — see **F4** |
| 14 | `4653890` | Same-sign diagonal `m = n`, `m² ≡ ±1 (q)` added and absorbed | boundary audit I3 | **J** — the class is real (`q=5,17,41,73` verified) and the old justification ("excluded by `m ≠ n`") was genuinely wrong |
| 15 | `4653890` | Admissibility block A1–A8 with explicit `q₀` | boundary audit §1 | **J** in structure; **W** in three roundings — see **F7** |
| 16 | `4653890` | B.4 band `[7.06, 32.18]`, `ε₀* = 1.5099`, `10^{13.98}` | boundary audit §2.3 | **J** for the band (recomputed `[7.0555, 32.1790]`); **W** for `1.5099` — see **F7** |
| 17 | `4653890` | Honest `liminf` sentence: `2/3 − 0.01` needs `q ≥ 10^{10^{29}}` | boundary audit §1.3 | **J** (thresholds recomputed; one rounding, **F7**) |
| 18 | `2ede6db` | `q₀(0.5)`: `10^{982} → 10^{914}`; bridge `10^{1964} → 10^{1828}` | forensics on the audit's `q^{-1/2}` bug | **J** — independently reproduced: A8 root `log q = 2103.73`, `= 10^{913.64}` |
| 19 | `2ede6db` | Ramp width `w` defined as an absolute constant; load-bearing paragraph (`1.4111` vs `1.5038`) | internal (certificate check §6) | **J** as a fact; **OH** in the use later made of it — see **F2** |
| 20 | `2ede6db` | A7 with `C_ϱ² = 6.56·10⁸` restored; `λ ≥ 8/9` noted; `D₀ ≤ T` displayed | boundary audit I8/I9b | **J** — `C_ϱ = 2e^{4.5}/I_b = 25609.8`, `C_ϱ² = 6.5586·10⁸` ✓ |
| 21 | `e38d03b` | **C1: "the reduction is NOT acyclic"; G2 = open well-foundedness of the Lemma 4.4/(R5) pair** | full-read v17 C1 | **W** — declared an open item that does not exist; see **F1** |
| 22 | `e38d03b` | C2 resolved as a mis-attribution (§6 is not Theorem S's zero side) | v17 C2 | **J** |
| 23 | `e38d03b` | The `q^{(λ-1)/2}` justification of the `o(1)` declared false and replaced | v17 M1 | **J** — the classes carrying that factor are empty at the endgame |
| 24 | `e38d03b` | Crossover criterion `8π → 12π`; moduli recomputed, review's own numbers corrected | v17 m4 | **J** — all three roots reproduce exactly (`10^{3.966}`, `10^{86.721}`, `10^{92990.6}`) |
| 25 | `e38d03b` | Lemma 4.3 "Import status" declaration; `b` declared undefined | v17 M8, M9 | **J** for `b` (**F5** shows it is worse than stated); **OH** for the import — **F2** |
| 26 | `4f422c7` | `m8`: residue count "at most two" → "up to four when `q ≡ 1 mod 4`" | v17 m8 | **J** — `r²≡1` has 2 roots, `r²≡−1` has 2 more iff `q≡1 (4)` |
| 27 | `8ee0213` | **(G3) the diagonal import elevated to a declared proof obligation** | v6 §2 | **OH** — see **F2** |
| 28 | `8ee0213` | (G2) renamed from "well-foundedness" to "(5.10) weight-import audit" | v6 §2 | **J** — and stronger than the article knows; see **F5** |
| 29 | `8ee0213` | Admissibility retitled "Conditional admissibility audit"; error budget marked "not yet a rigorous constant theorem" | v6 §3 | **J** — and necessary, given **F8** |
| 30 | `b973bbf` | **C1 reversed: "the dependency graph is acyclic as written"** | v7 §3 | **J** — this is the correct verdict; see **F1** |
| 31 | `b973bbf` | Diagonal coefficient `[φ(q)−1]/(q−2) = 1` exactly | v7 §2 | **J** — `φ(q)−1 = q−2` for prime `q` |
| 32 | `b973bbf` | Bridge: `W`-weighted form needs only `Q > q₀`, not `Q > q₀²` | v7 §6 | **J** — `supp W ⊂ [1,2] ⇒ q ≥ Q` |
| 33 | `b973bbf` | Bridge weight representation (raw sums `w_q = W(q/Q)`) disambiguated | v7 §6 | **J** |
| 34 | `b973bbf` | Lemma 4.4's stale "Lemma F certifies this lemma's weight hypothesis" removed **from the statement** | v7 §3 | **J**, but **incompletely applied** — see **F4** |
| — | not applied | Abstract's "weaker smoothness class" | v17 m1 | **OH** (under-claim) — see **F9** |
| — | not applied | Case (i) one `log X` short | v17 m9 | **W** (minor over-claim) — see **F10** |

---

## 2. Findings

### F1 — OVER-HEDGE, since reverted: the acyclicity retraction (change #21)

**What happened.** The full-read review v17 found the document giving two
opposite verdicts on circularity: (R5) said "no cyclic dependency remains in the
reduction"; Appendix B.5 said the surviving `Lemma 4.4 ↔ (R5)` pair might still
be circular. v17 offered two fixes — (a) adopt B.5's pessimistic reading, (b)
"if (R5)'s one-directionality argument is genuinely complete, delete B.5's
sentence". The applier took (a) **without testing which of the two was true**,
and manufactured a second declared open item, (G2) = "whether the surviving pair
is well-founded".

**Verdict: the graph is acyclic, and (a) was the wrong branch.** The article's
own text establishes it:

* Lemma F derives `B̄(τ)² ≪ l²` from character orthogonality, a
  Chebyshev–Mertens diagonal bound and `X < q/2` alone — no input from Lemma 4.4
  (Appendix B.2–B.3, machine-checked in `DecouplingLemma.lean`). Edge
  `Lemma 4.4 → (R2)` deleted.
* (R5) writes `source (5.10) → weight extraction → Lemma 4.4's counting`, with
  no output of Lemma 4.4 feeding back.
* Lemma 4.4 is consumed only by the assembly of §5.

A finite directed graph with one edge deleted and the remaining chain
one-directional is acyclic. "Whether the pair is well-founded" is not a question
a two-node path can pose. v7 §3 says exactly this ("Om detta är den avsedda
grafen är den strukturellt acyklisk … Jag skulle ta bort ↔-språket helt"), and
the working tree has adopted it.

**Status.** OVER-HEDGE at `8ee0213`; **corrected at `b973bbf`** (committed and
logged during this audit).

**Cost of the episode.** For the ~50 minutes between `e38d03b` and `b973bbf`
the abstract, the status note, §6, §7, B.5 and five package sites asserted an
open problem that does not exist, and review package v2-sync/v3-sync was built
in that state. If any package copy went out on 16/8, it needs the same erratum
treatment as the Lemma 4.4 scope withdrawal.

---

### F2 — OVER-HEDGE: (G3), the diagonal import, rests on three false premises

This is the largest finding. (G3) was created by review v6 §2 on the argument
that "the taper convention alone moves the limiting moment constant, so an
unspecified import is no longer bibliographic housekeeping but load-bearing
mathematics". Each of the article's three supporting statements is wrong.

**(i) The section cited does not contain the object.** The article says, in four
places (Lemma 4.3's proof, §7 (G3), Appendix B.3, and the package's import
ledger), "the source paper's **§5.2** evaluation of `𝒟`". The article
explicitly pins **v1** ("all source-paper references in this article pin v1",
§2). In v1:

* **§5.2 is "The trace"** (Proposition 5.3, `source-v1.txt:876–878`).
* `𝒟` is evaluated in **§5.4 "Evaluation of M"** (`:1030`), in the paragraph
  beginning "**D.** For n = m the first inner integral is `T − |x|` …"
  (`:1089–1096`) and in **Proposition 5.6** (`:1063–1067`).

`§5.2` is the v2 numbering. The one import the document elevates to a proof
obligation is cited to the wrong section of the version it pins.

**(ii) The substitution `log(T/2π) ⇝ l = log(qT/2π)` is derived in the source,
in a section the article never cites.** (G3) says the substitution is "asserted
rather than derived"; `PLAN.md` says writing it "requires the source paper's
§5.2 in hand and a derivation this article does not contain". But v1 **§7.3
(Dirichlet L-functions)**, `source-v1.txt:1465–1483`, does it explicitly:

> "in Propositions 5.3, 5.6, 5.7 the coefficients `aₙ` acquire unimodular
> factors `χ(n)n^{±i·}`, **which leave the diagonal `D` unchanged**
> (`|χ(n)|² = 1`) and enter Lemma 5.2 and all other bounds only through `|aₙ|`;
> `µ_χ = (1/2π) log(q|τ|/2π) + O(τ⁻²)` satisfies (2.8)–(2.10) **with `ℓ₁`
> replaced by `ℓ₁,χ := log(qT/2π) + 2log2 − 1`**, and `λ₁ = L/ℓ₁,χ → λ as q is
> fixed."

That is the import specification (G3) asks for, written by the source's own
author. It also settles where the substitution lives: **not in `𝒟`** — `𝒟`
contains no density factor at all — but in the archimedean part `µ`, i.e. in
step **(R3)**, which the article ports separately and whose local justification
it already supplies (Appendix B.3 Step 6: Binet/Stirling with explicit constants
gives `M(τ)² = l²/(4π²)(1+O(1/l))` on `I`). **(G3) attributes to Lemma 4.3 a
substitution that Lemma 4.3 does not perform.**

**(iii) The taper-convention argument is answered inside the source.** v6's
decisive reason was that the `1.4111` vs `1.5038` measurement shows the import
hides a convention that matters. The source does not hide it:

* `(2.11)`: the ramp width is a free parameter, `1 ≤ w ≤ L/8` (`:382`).
* `:383`: "**The reader loses nothing by taking `w = 1`**; we keep `w` free
  because the numerical illustrations of §8 use ramps proportional to `L`."
  — i.e. the source names both conventions and picks ours.
* **Remark 5.9 (Effectivity)** (`:1222–1229`) gives the *exact* finite-`L` taper
  factor `a²(1+λ₁²/3)/(b + λ₁²J_T)`, states it "for `w = 1` equals 0.89 at
  `L = 4.4` and 0.975 at `L = 16` and tends to 1 only like `1 − O(1/L)`".
* `:1443–1446`: "A ramp of fixed width `w = 1` is the minimal repair and costs
  `O(1/L)`."
* **§7.1** (`:1339–1341`) lists the *minimal* window hypotheses under which
  §§4–5 go through: "`φ ∈ C_c²` even, `0 ≤ φ ≤ 1`, `supp φ = [−L/2, L/2]`, `φ`
  nonincreasing in `|u|`, `‖φ″‖₁, ‖(φ²)″‖₁ ≪ 1`." The Gevrey flat-top of
  Appendix A satisfies every one of them at `w = 1`.

So the article's own `1.5038` discovery is a **re-derivation of the source's
Remark 5.9**, not evidence of a hidden convention. And the article's Gevrey
window is not an off-specification substitution: it sits inside the source's own
admissible class, and Remark 7.2(iii) — the remark the whole project answers —
says the family version "requires a different **(Gevrey-class) taper in
Proposition 4.2**", locating the needed change in §4, *not* in §5.

**(iv) The article suppresses its own corroboration.** `gevrey-window-functional.md`
verifies, in closed form for **our** window with `w = 1`, that the `(b + λ²J)`
shape evaluates to `m(λ) = 1/λ + λ/3` with rate `4/3 + 0.6429136/L + O(L⁻²)`,
agreeing with independent quadrature to `≤ 8.9·10⁻¹⁶`.
`certificate-empirical-check.md` §3.2 confirms that `m(λ)` is the exact flat-top
limit of the actual Gram object to five digits (`1.41088` vs `1.41111` at
`λ = 0.9`) and to 2–3 % against 80,153 real per-character instances. None of
this appears in Lemma 4.3 or in (G3).

**Proposed correction.** Keep an item, narrow it, and get the citations right:

> **(G3) The `q`-uniformity of the source's §7.3 transfer.** Lemma 4.3 imports
> the evaluation of `𝒟` of the source's **§5.4** (Prop. 5.6, the "D."
> paragraph), transferred to a Dirichlet character by its **§7.3**, which states
> that `χ` leaves `𝒟` unchanged and replaces `ℓ₁` by
> `ℓ₁,χ = log(qT/2π) + 2log2 − 1`. Both transfers are stated there for **fixed
> `q`**; what is not established anywhere is their uniformity as `q → ∞` with
> `T = (log q)^{2+ε₀}` — the regime Remark 7.2(iii) calls "not carried out here".
> Two items must be checked: the `O_q(·)` in the source's Lemma 5.1 for the
> coefficients `Λ(n)χ(n)` (this article's local `O((log q)²/q)`, in fact zero
> under A5), and the `O(τ⁻²)` in `µ_χ` uniformly in `q` (this article's
> Appendix B.3 Step 6). The window hypotheses are *not* at issue: the Gevrey
> flat-top with `w = 1` satisfies the source's own minimal list (§7.1), and
> `w = 1` is the source's own default (`(2.11)`, Remark 5.9). Also to be
> recorded: this article writes `l = log(qT/2π)` where the source writes
> `ℓ₁,χ = l + 2log2 − 1`, a relative `O(1/l)` shift in `m(λ)`, below the stated
> error but not yet reconciled.

That is a real, checkable, and much smaller obligation. As presently written
(G3) tells a referee that the constant `2/3` rests on an unwritten citation,
when in fact it rests on a written citation to the wrong section number plus a
numerically verified window computation the article does not mention.

---

### F3 — OVER-HEDGE: (G1)'s risk description ("a hidden `(log q)^C`")

(G1) is genuinely open — the substitution of the function `B̄(τ)B̄(τ′)` for the
constant `B²` has not been run through the source's Lemma 5.4. That declaration
is **justified**. What is over-hedged is the risk statement:

> "until the 'log-factors' are written out, a hidden `(log q)^C` can destroy the
> `o(1)` for `ε₀ < C`".

The source's log-factors are not hidden; they are printed. v1 Lemma 5.4
(`:960–965`) reads `tr G̃² = M + O(L·l·log l·(l² + X))`, and its proof carries
`|E₁| ≪ L³B² log L` (`:995`) and `|E₂| ≪ L²Ψ₀B·BLl ≪ L³B² l log L`
(`:1026–1027`). Every envelope moment it consumes is explicit in `(2.18)`:
`Ψ₀ = ∫ψ = 4 + 2log(c_ϱL/4w) ≪ log L`, `∫ψ|r| = 8 + 8log(c_ϱL/4w) ≪ log L`,
`∫ψ² ≤ 8L`. The only new growth the substitution introduces is `B̄(τ)`'s
`log(2 + |τ|/T)`, which is again logarithmic. **Nothing in this route can
produce a `(log q)^C`**; the worst possible loss is a power of `log L = log log q`.

Indeed, substituting `B² → l²` directly into the source's *stated* conclusion
gives an error/main ratio of `l·log l/T ≍ (log q)^{-1-ε₀}·log log q` — a full
`log q` **better** than the `(log q)^{-ε₀}` the article claims for this step.
Review v7 §4 reaches the same conclusion ("det gör det plausibelt att de
relevanta weighted-L¹-momenten är O(ℓ)") and correctly labels it an inference
rather than a proof.

**Proposed correction.** Replace the `(log q)^C` sentence with: "the source's own
accounting is explicit — `E₁ ≪ L³B² log L`, `E₂ ≪ L³B² l log L`, with all
envelope moments bounded by `(2.18)` — so the loss from the substitution is at
most a power of `log log q`; what is not done is the re-run with the
`τ`-dependent `B̄` in place of the constant `B`, and until it is done the
resulting exponent is not certified."

---

### F4 — OVER-HEDGE with a wrong reason, and a v7 item left half-applied

**The restriction (change #13).** The boundary audit's item I2 withdrew
Lemma 4.4's uniformity over `T ≥ 1`, on the reasoning that "Lemma 4.4's weight
hypothesis is certified by §6 (R5) out of the §5 machinery, whose end-effect step
(R2) is decoupled *only* by Lemma F, whose hypothesis is `X < q/2`".

That reasoning is false, and the article now says so itself. Lemma F certifies
**(R2)'s majorant**; Lemma 4.4's weight hypothesis comes from **(R5) and the
source's (5.10)**, which carry no `X`-vs-`q` hypothesis at all. v7 §3 demanded
that all such text be removed; `b973bbf` removed it **from the statement**
(lines 1325–1329) and **left it in the proof** (lines 1457–1461, verified present
at `b973bbf`):

> "Outside that regime, at `X ≥ q`, all four classes are live, but the weight
> hypothesis is then no longer certified by Lemma F, which assumes `X < q/2`."

So the lemma's statement and its proof now contradict each other on the same
page. **This is a v7 item reported applied and not applied.**

**Is the withdrawn claim true?** The counting itself is uniform. At fixed
`λ < 1` the three terms of the lemma, measured against `Tl`, are

```
X(log X)³/q · 1/(Tl)      = q^{λ-1} T^{λ-1} (log X)³/((2π)^λ l)   → 0
√X(log X)³/√q · 1/(Tl)    = q^{(λ-1)/2} T^{λ/2-1}(log X)³/l        → 0
(log qX)³/(Tl)            ≍ (log q)^{-ε₀}                          → 0
```

for every `T ≥ 1`, since `q^{λ-1} → 0` beats every log power and `T^{λ-1} ≤ 1`.
Case (iv)(a)'s repair likewise uses only `mn ≥ q−1` on the class and the
`r(m)`-cycling bound, neither of which needs `X < q/2`. So **the withdrawn
uniformity claim was true at fixed `λ < 1`, and was withdrawn for a reason that
belongs to a different lemma.**

**Proposed correction.** Either restore the claim in its honest form —

> "The counting is uniform over `T ≥ 1` at fixed `λ < 1`; we state and use it
> only on `X < q/2`, the regime Theorem 1.1 occupies, because that is where the
> case analysis has been stress-tested and where cases (i)–(iii) are empty. The
> restriction is a matter of scope, not of validity, and it is not a
> consequence of Lemma F, which certifies (R2)'s majorant and not this lemma's
> weights."

— or keep the restriction and delete the Lemma-F sentence from the proof. What
cannot stand is the present state, in which the statement disavows a reason the
proof still gives.

---

### F5 — the (G2) declaration is justified, and the audit it asks for already has its first finding

(G2) is real: no derivation of `∫_I (n/m)^{it}dt`, of `∫_I (mn)^{it}dt`, or of
the outer constant `b` exists anywhere in the repository — not in
`family-theorem-draft.md`, `gevrey-family.md`, the `.tex` files, Lean, or the
Python. Every occurrence is the bound stated and attributed to (5.10). The only
place `2πbL` is written with a definition is a **blockquote of the source** in
`experiment-5.4/BRIEF.md`. **Verdict: JUSTIFIED.**

It is also worse than the article says. In v1, (5.10) (`:1077–1088`) reads

```
M[P_X,P_X] = (1/2π²) Re Σ_{n,m} a_n a_m ∫_{-T}^{T} Φ(x)² n^{ix}
              [ ∫ (n/m)^{iτ'} dτ' + ∫ (nm)^{iτ'} dτ' ] dx
```

so the **outer constant of (5.10) is `1/(2π²)`**; `2πbL` is `∫Φ²` (`:1039`), and
the per-pair prefactor the source actually uses is `|α_n^±| ≤ πbL` (`:1114`),
giving a composite weight of order `bL/π`. The article writes the weight as
`2πbL·min(T, 2/|log(m/n)|)` — **`2π²` times the source's**. Because the article
states it as an upper bound and `b` cancels in the ratio against the main term,
nothing downstream breaks; but the claim that the displays "carry its outer
constant, written here as `2πbL`" is not accurate, and this is precisely the
class of error (G2) exists to catch. Worth recording in (G2) as its first
confirmed finding rather than leaving the audit purely prospective.

---

### F6 — WRONG (introduced by review v3 §6): the piecewise envelope is valid but too weak for the proof that consumes it

Review v3 §6 correctly observed that `ψ(r) ∝ (1+w|r|)|r|^{-1}e^{-(2/3)√(w|r|)}`
is not globally integrable at the origin, and proposed "a trivial constant bound
for `|r| ≤ 1` and the Gevrey bound for `|r| > 1`". The article adopted it
verbatim (Appendix B.6): `ψ(r) := ‖φ‖₁` for `|r| ≤ 1`.

The repair is valid — `|φ̂| ≤ ‖φ‖₁` everywhere — but it is the wrong constant on
the wrong interval, and it breaks the moment the imported proof consumes.
`0 ≤ φ ≤ 1` on a support of length `L` gives `‖φ‖₁ ≍ L`, so

```
Ψ₀ = ∫ψ  ≥  2L        (article's envelope)
Ψ₀ = ∫ψ  =  4 + 2log(c_ϱL/4w) ≪ log L     (source's (2.18))
```

— a loss of a factor `≍ L/log L`. And `Ψ₀` is not decorative: the source's
Lemma 5.4 proof uses it linearly, `|E₂| ≪ L²·Ψ₀·B·BLl`. Substituting the
article's envelope into the very import (G1) is about would inflate `E₂` by
`L/log L` and turn the claimed ratio `≍ Ll/T = (log q)^{-ε₀}` into something that
is not `o(1)` for small `ε₀` — i.e. it would manufacture exactly the failure
(G1) is worried about, out of a repair to an unrelated singularity.

The article's defence — "the decay branch is stronger than the `r^{-2}` the proof
needs" — is true of the branch it names and silent about the branch that does the
damage.

**Proposed correction (one symbol).**

```
ψ(r) := min{ ‖φ‖₁ ,  C_ϱ(1 + w|r|)|r|^{-1} e^{-(2/3)√(w|r|)} }
```

i.e. take the minimum rather than splitting at `|r| = 1`. The two branches cross
at `|r| ≍ C_ϱ/L`, so `∫ψ = O(C_ϱ) + O(C_ϱ log L) ≪ log L` with an absolute
constant, `Ψ₀` is restored, integrability at the origin still holds, and the
statement "stronger than the `r^{-2}` the proof needs" becomes true of the whole
envelope instead of half of it.

---

### F7 — WRONG (numerically minor): four roundings in the optimistic direction

All recomputed from the article's own definitions
(`D₀ = (3λ/8)²(1+ε₀/4)²l²`, `C_ϱ = 2e^{4.5}/I_b`, `H(λ) = 2 − 1/λ − λ/3`).

| article | exact root | direction | proposed |
|---|---|---|---|
| `q₀(1) = 10^{169}` (A7) | `log q = 390.165` = `10^{169.447}` | rounded **down** | `10^{170}` |
| `q₀(2) = 10^{77}` (A7) | `log q = 177.611` = `10^{77.136}` | rounded **down** | `10^{78}` |
| bridge `Q > 10^{154}` (`ε₀=2`) | `10^{154.271}` | rounded **down** | `10^{155}` |
| "A5 holds for all `q ≥ e³` when `ε₀ < 1.5099`" | `ε₀* = 1.509810…` | rounded **up** | `ε₀ < 1.5098` |
| "`2/3 − 0.01` needs `q ≥ 10^{10^{29}}`" | `log₁₀q ≥ 1.7276·10^{29} = 10^{29.238}` | rounded **down** | `10^{10^{29.2}}` |

A threshold rounded down is a threshold the article does not have. The amounts
are trivial; the inconsistency is not, because two paragraphs later the same
document states and applies the correct convention: the crossover moduli "are
rounded **up** here, the understating direction being the optimistic one". The
`q₀` table should follow its own rule. (v17's own m16 computed `10^{170}` and
`10^{78}` and recorded them as "matches" rather than as corrections.)

Everything else recomputed **reproduces exactly**: `q₀(0.5)`: A8 root
`log q = 2103.73 = 10^{913.64} → 10^{914}` ✓; A7 at `ε₀=0.5`: `10^{361.3}` (not
binding) ✓; crossovers `10^{3.966}/10^{86.721}/10^{92990.6}` ✓; B.4 band
`[7.0555, 32.1790] → [7.06, 32.18]` ✓ and `32.179/log 10 = 13.976 → 10^{13.98}`
✓; `C_ϱ² = 6.5586·10⁸ → 6.56·10⁸` ✓; `H ≥ 0.5` at `loglog q = 5.3723`,
`q = 10^{93.53}` ✓; `H ≥ 0.6044` at `12.147`, `q = 10^{81904}` ✓;
`(9−√69)/2 = 0.34669 → 0.3467` ✓; `2 − 9/16 − 4/3 = 0.10417 → 0.104` ✓;
`(3/8)² = 9/64` vs vacuity `1/6` ✓; `m(0.9) = 1.41111` ✓;
`5/6 − H_dist = (1/3)/loglog q` (half the `2/3` rate) ✓; `(3 − 4/3)/2 = 5/6` ✓;
m8's residue count ✓ (`q = 5,17,41,73` all verified as `r² ≡ −1`).

---

### F8 — the `8π` is not derived by the computation the article displays

Not a review-introduced error, but it entered the article from the audit and now
carries the largest number in the paper. The article justifies the constant as

> "with constant `≍ 8π`: `(log qX)³ ≈ 8(log q)³` against `Tl ≍ (log q)^{3+ε₀}`"

The displayed arithmetic yields **8**, not `8π`. And the certificate budget is a
ratio against `avg N ≈ Tl/2π`, not against `Tl`, which would give **`16π`**. The
boundary audit records the ambiguity ("the `2π` bookkeeping between `Tl` and
`avg N` can move it by a factor 2") and quantifies the consequence: a factor-2
change in that constant moves `log q₀` at `ε₀ = 0.5` by `2^{1/ε₀} = 4`, i.e.
`10^{914} → 10^{3357}`.

So `q₀(0.5) = 10^{914}` — and with it the bridge's `10^{1828}` — is determined by
a constant the article does not derive. The "Conditional admissibility audit"
retitling (change #29) covers this, which is why it is **justified**; but the
article should say *which* constant is the soft one, since the table's own
`ε₀ = 0.5` row is binding "through the `8π(log q)^{-1/2}` off-diagonal term".

---

### F9 — OVER-HEDGE not applied: the abstract undersells the window

The abstract still describes the Gevrey-2 taper as having a "**weaker**
smoothness class" than the source's window. The source's profile is `ϱ ∈ C³`
(`source-v1.txt:380`); Gevrey-2 is `C^∞`. The body says so twice — "stronger than
the `r^{-4}` the source uses here" (line 1085) and "the decay branch is stronger"
(line 2515). v17 flagged it (m1); it was not applied. Proposed: "same support,
**stronger** smoothness class (Gevrey-2 rather than `C³`), provable transform
decay" — or, if "weaker than analytic" was meant, say that.

---

### F10 — WRONG (immaterial): case (i) is one `log X` short

Case (i) of Lemma 4.4's proof concludes `≪ X(log X)²/q + √X(log X)²/√q`, but the
weight it uses is `2πbL·min(·)` with `L = log X`, and the two prime sums supply
two more: the correct product is `(log X)³·(2X/q + √X/√q)`. The lemma's *first*
term already carries three (supplied by case (ii)); its **second** term should
read `√X(log X)³/√q`. Immaterial where the lemma is used — under `X < q/2` that
term is `O((log X)³)` and is absorbed by the standalone `(log qX)³` — but it is a
stated bound the proof does not establish. v17 flagged it (m9); not applied.

---

## 3. Answer to the question

**Is the current document's account of itself accurate in both directions?**

**Downward (over-claiming): yes, with three trivial exceptions.** The
under-hedging hunt turns up nothing structural. Every genuinely open thing is
declared; two false justifications the document used to give (the `q^{(λ-1)/2}`
argument for the `o(1)`, and "`m = n = 1` excluded by the off-diagonal
restriction") were found by internal review and are gone, with their retractions
printed. The only over-claims left are the four optimistic roundings of **F7**,
the missing `log X` of **F10**, and the undetermined `2π` in **F8** — none of
which changes a conclusion.

**Upward (under-claiming): no.** The document currently declares more open than
it has:

* **(G3) as written is not the obligation the article has.** Its section
  citation is wrong for the version the article pins; the substitution it calls
  "asserted, not derived" is derived in the source's §7.3; the taper-convention
  argument that created it is answered by the source's own `(2.11)`, Remark 5.9
  and §7.1; and the article's own five-digit numerical confirmation of `m(λ)`
  for its own window goes unmentioned. A real, much narrower item survives
  (`q`-uniformity of the §7.3 transfer at polylog `T`) and should replace it.
* **(G1) is open but not that open.** The source's Lemma 5.4 has fully explicit
  log-factors and explicit envelope moments; the "hidden `(log q)^C`" scenario
  the article warns of cannot arise from this route.
* **Lemma 4.4's scope restriction** is a scope choice presented as a validity
  limit, justified by a dependency the same page denies — and the retracted
  justification is still printed in the proof.
* **The abstract** calls a stronger smoothness class weaker.

And one over-hedge that *was* a fabricated open item — the acyclicity
retraction (**F1**) — has already been reverted, by the v7 application committed
as `b973bbf` during this audit.

**The pattern worth naming.** The failure mode is not sloppiness; it is that
**the reviews were treated as authorities on the source paper rather than as
readers of this article**. v6's G3 argument, v17's C1 fix-(a), and v3's envelope
repair are all cases where the reviewer reasoned correctly *from the article's
own text* and the article's own text was wrong or incomplete about the source.
Nobody re-opened `claude-2026-more-than-two-thirds.pdf` before applying them.
Four of the five findings above dissolve on a single reading of v1 §§5.4, 7.1,
7.3 and Remark 5.9.

**Recommended order of repair:** F4 (delete the stale proof sentence — it is a
live self-contradiction, still present at `b973bbf`) → F2
(rewrite (G3); fix the four `§5.2` citations) → F6 (one-symbol envelope fix) →
F3, F9 → F7, F10.

---

*Recomputation scripts:*
`/private/tmp/claude-501/-Users-pruzze-Dev-artifacts/5643f027-509e-4971-addb-76c6b1820f0f/scratchpad/recompute.py`,
`r2.py`. Source-paper line references are to the `pdftotext -layout` extraction
of `claude-2026-more-than-two-thirds.pdf` (v1).
