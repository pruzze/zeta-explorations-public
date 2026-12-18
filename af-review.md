# Hostile referee report: Alpöge–Furman, arXiv:2608.13637v1

**Target.** `external-review/alpoge-furman-2608.13637.pdf` (17 pp, arXiv stamp 13 Aug 2026,
title-page date "August 17, 2026"), "More than two thirds of the zeros of the Riemann zeta
function are simple and on the critical line". Structurally this is the source paper's v2
(numbering Prop 4.1–4.3, 5.2–5.5, Thm 5.7, Lemma 5.6), with the AF author line and an
expanded Appendix A.

**Method.** Every load-bearing display recomputed by hand or numerically; ammunition used:
`source-paper-v1v2-diff.md` (the pre-existing Prop 5.5 candidate),
`experiment-5.4/VERIFICATION-OF-RECORD.md` (line-by-line audit of the end-effects proof),
the Lean repository `anthropics/zeta-23-lean` at tag `v1.0`
(commit `3635e74826a4c1fcece7d1cd2b6fa75e43a00510`, fetched file by file),
the local v1 PDF (`claude-2026-more-than-two-thirds.pdf`) for deleted-content questions, and
primary-source literature checks (PRZZ arXiv:1802.10521 full text; Wu QJM 66 (2015)).

**Shielding statement, up front.** The kernel-checked surface — Theorems A and B in ε-form
(`two_thirds_on_critical_line`, `thmB₀_mult`, `thmC₀_mult`, the Montgomery–Taylor
comparators; Appendix A, pp. 14–16) — carries no rates and no intermediate error terms.
Every finding below lives strictly on the prose-only surface (stated error exponents, a
cross-term proposition, the records sentence, the six-line Theorem B proof). Where the Lean
covers the same ground it proves the *correct* forms — which is precisely what turns two of
the findings into prose-vs-Lean mismatches rather than mathematical damage.

---

## ERRATA-GRADE (4 findings)

### E1. Proposition 5.5 (p. 10): the cross-term bound `M[P_X,Π_X] ≪_χ L²√X` is not delivered by its proof; their own Lean proves only `≪ LX`

**Quote (statement, p. 10):**
> "Proposition 5.5 (Cross terms). M[µ,P_X], M[µ,Π_X], M[P_X,Π_X], M[Π_X,Π_X] ≪_χ L²√X."

**Quote (proof, last sentence):**
> "Next, on I we have |Π_X| ≤ 3√X/T, 0 < µ ≤ l, |P_X| ≤ √X (by (2.4), (5.5), T ≥ T₀), and
> sup_τ ∫_I Φ(τ−τ′)²dτ′ ≤ 2πbL; the remaining three bounds follow by inserting these sup
> bounds into the definition of M[·,·] (an integral over a region of τ′-length T)."

**Recomputation.** Inserting exactly those sup bounds:
- `M[µ,Π_X] ≤ l·(3√X/T)·2πbL·T ≍ lL√X = L²√X` ✓ (L = l);
- `M[Π_X,Π_X] ≤ (3√X/T)²·2πbL·T ≍ LX/T ≍ L` ✓ (X = T/2π);
- `M[P_X,Π_X] ≤ √X·(3√X/T)·2πbL·T = 6πbLX ≍ LX`. But `LX = LT/2π` versus the claimed
  `L²√X ≍ L²√(T/2π)`: the ratio is `√X/L = e^{L/2}/L → ∞`. **The proof yields ≪ LX, which
  exceeds the claimed L²√X by the unbounded factor √X/L.**

**Corroboration 1 (v1).** v1's Prop 5.7 stated the four bounds separately, with
`M[P_X,Π_X] ≪ LX` — correct and matching the (unchanged) proof. The v2 "uniformization" to
one bound is a regression that survived into the published paper (this confirms the
`source-paper-v1v2-diff.md` §3/A11 finding against the published text).

**Corroboration 2 (prose-vs-Lean mismatch).** `Zeta23/PrimeSideA.lean` at tag v1.0 proves
the four bounds in v1's form, and for the third:
> `/-- **[prop:cross] (iii)** (§5.4): 𝓜[P_X,Π_X] ≪ L X. Proof (§5.4): |P_X| ≤ √X (H-cheb)
> and |Π_X| ≤ 3√X/T on I: ≤ √X·(3√X/T)·T·2πbL ≤ 6π·LX. -/`
> `theorem prop_cross_PPi … |Mform F.Phi p.T (Zeta23.PX p.X) (Zeta23.PiX p.X)| ≤ C * (p.L * p.X)`
with `C = 6π`. The kernel-checked bound is `LX`; the paper prints `L²√X`. (The Lean file
headers still carry v1's title, "…lie on the critical line".)

**Downstream in their paper: harmless.** Theorem 5.7's proof absorbs the cross terms as
`O(L²√X)` inside `(a²L²)^{-1}(M[µ,µ]+M[P_X,P_X]+O(L²√X))`; with the corrected `LX` the
contribution is `(a²L²)^{-1}·O(LX) = O(X/L) = O(N/L²)`, swallowed by the error already
present. No constant changes. **Fix:** state `M[P_X,Π_X] ≪_χ LX` (or supply the missing
oscillation argument — `∫Φ(τ−τ′)²X^{iτ′}dτ′ = 2πg(L)X^{iτ}e^{...} = 0` by (5.11) since
`g(±L) = 0` — if the sharper bound is wanted; the printed proof does not contain it).

### E2. Proposition 5.2's error term (p. 8) is a factor L stronger than its proof (and the Lean) support; Theorem 5.7 inherits it; Remark 6.1 contradicts both and betrays the correct form

**Quote (statement, p. 8):**
> "Proposition 5.2 (Reduction to the double integral).
> ‖G̃+Ẽ‖²_HS = (1/(a²L²)) ∬_{I×I} \widehat{φ²}(τ−τ′)² ν_X(τ)ν_X(τ′) dτ dτ′ + O_χ(N log L / L²)."

**Recomputation.** The proof's own final bounds are `|E₁| ≪ L³B²log L` and
`|E₂| ≪ L²·Θ₀B·BLl ≪ L³B²l log L` (both verified line by line; the lattice-tail constants
`10Θ₀² + 6C_χΘ₀/h` and the split at `j = C_χ/(hΘ₀)` check out, with room — my recount gives
`10Θ₀² + 4C_χΘ₀/h`). Since `‖G̃+Ẽ‖²_HS = (aL²)^{-2}∬K²νν′`, the resulting error is
`(E₁+E₂)/(a²L⁴) ≪ B²·l·log L/L`. With `B² ≍ X` (B = l + 4√X, X = e^L) and `N ≍ XL` this is
`≍ X log L = N·log L/L` — **not** `N log L/L²`. The printed error equals exactly the E₁
contribution; E₂ exceeds it by the factor `l`, and E₂'s size is genuine within this method
(the `∫_{τ∉I}|ν_X|σ ≪ BLl` step really produces `log T ≍ l` from
`∫_0^{2T} min(Θ₀, C_χ/Δ)·(L/2π) dΔ`; cf. VERIFICATION-OF-RECORD §2.16–2.18, which located
the same `log T` production point in the identical v1 proof).

**Corroboration (prose-vs-Lean mismatch).** `Zeta23/PrimeSideA/Ends.lean` at v1.0:
> `theorem lem_ends … |trGt2A p F - MtotalA p F| ≤ C * (p.L * p.l * Real.log p.l * (p.l ^ 2 + p.X))`
with `trGt2A = L⁻² Σ_{k,l<d} G_{kl}²` (`Defs.lean` line 144). Converting to the published
normalization (`‖G̃+Ẽ‖²_HS = trGt2A/(a²L²)`): the kernel-checked error is
`C·L·l·log l·(l²+X)/(a²L²) ≍ X log L ≍ N log L/L`. The paper's `N log L/L²` would require the
Lean bound to be `L·l·log l·(l²+X)/L = l·log l·(l²+X)`, which is not what is proved. The
Lean file even remarks (Ends.lean header): "the paper gets L³B² log L here [E₁]; the slack l
is free since 𝓔₂ is the dominant term anyway" — E₂ dominant at `L³B²l log l`, i.e. the
authors' own formalization records the weaker form.

**Cascade.** Theorem 5.7 (p. 11) states `‖G̃‖²_HS = (R(ψ) + O_χ(L^{-1}))N(T,2T)`, quoting
Prop 5.2's error as printed. With the corrected Prop 5.2 the provable statement is
`R(ψ) + O_χ(L^{-1}log L)`. All other contributions in Theorem 5.7's proof were recomputed
and are genuinely `O(N/L)` (rescaling `O_χ(1)` per-object errors; `ℓ₁²/L² = 1+O(1/L)`;
cross terms `O(N/L²)` after E1's correction; tail `≪ √N·T^{-1/2}`), so the log L loss comes
from Prop 5.2 alone.

**The internal witness.** Remark 6.1 (p. 12), verbatim:
> "Tracking errors gives N₀ˢ(T,2T) ≥ (2 − R(ψ) − c_ψ (log log T / log T))N(T,2T) for
> T ≥ T₀(ψ,χ), **the log log T from Proposition 5.2**."
`log log T / log T = log L / L` — exactly the corrected relative error, and *inconsistent*
with the printed Prop 5.2 (whose `N log L/L²` would contribute only `loglog T/log²T`, making
the printed rate `c/log T` with no loglog at all). Remark 6.1 is only explicable if the
authors' own error-tracking used `N log L/L`. So the paper simultaneously prints the
overstated error (Prop 5.2, Thm 5.7) and the rate that only the correct error produces
(Remark 6.1).

**Downstream: harmless.** Theorems A and B need only `o(N)`; the Lean end-to-end theorems
are ε-form and unaffected. **Fix:** `L²` → `L` in Prop 5.2's error; `O_χ(L^{-1})` →
`O_χ(L^{-1}log L)` in Theorem 5.7. Remark 6.1 is already correct.

### E3. Abstract + §1.1: "the previous unconditional records are 5/12 and 0.6603" — the 5/12 is misattributed to the simple-and-on-line count

**Quote (p. 2, §1.1):**
> "The previous unconditional records are 5/12 for N₀ˢ/N [PRZZ20] and 0.6603 for N_d/N [Wu15]."
(and the abstract: "the previous unconditional records are 5/12 and 0.6603", where the
paper's headline statistics are simple-and-on-line and distinct.)

**Primary-source check (PRZZ, arXiv:1802.10521, verified in the full text):**
> "An interim optimization of the parameters at our disposal yields κ > 0.417293 **and
> κ\* ≥ 0.407511 where κ\* denotes the proportion of simple zeros on the critical line**."
> "…letting ε → 0 yields κ ≥ 0.417293962. Using only a linear polynomial in Q yields the
> proportion of simple [zeros] … κ\* ≥ 0.407511457."

So PRZZ's 5/12 (= 0.41667) is the record for `N₀/N` (on the line, with multiplicity); their
simple-and-on-line record is **0.4075 < 5/12**. Attributing 5/12 to `N₀ˢ/N` overstates the
prior record (a conservative error — it understates AF's own improvement — but factually
wrong in a published abstract). **Fix:** "5/12 for N₀/N and 0.40751 for N₀ˢ/N [PRZZ20]".

**The 0.6603 half is correct.** Verified: X. Wu, "Distinct zeros of the Riemann
zeta-function", Q. J. Math. 66 (2015), 759–771, proves more than **66.036%** of zeros
distinct — right value, right paper, right statistic; no later ζ-distinct improvement found
(Qin–Wu 2022's 66.79% is for Dirichlet L-functions, t-aspect). NOT-A-DEFECT on that half.

### E4. Theorem B's six-line proof (p. 12): both of its explicit formulas are wrong (sign of the conductor term; Γ-shift exponent)

**Quote (verbatim from the PDF text layer):**
> "Proof of Theorem B. Replace ζ by L(s,χ), χ primitive mod q: in (2.1), µ gains
> −(log q)/2π and the Γ-factor shifts to (1+a_χ)/4 + iτ/2, Λ(n) becomes Λ(n)χ(n), and the
> pole terms are absent for χ ≠ χ₀. The functional equation still pairs ρ ↔ 1−ρ̄.
> Propositions 4.1–5.5 and Theorem 5.7 go through with O_q(·) errors (|χ| ≤ 1); the chain
> (1.2) is unchanged."

**(a) The sign.** With their µ (§2.1: `µ(τ) = (1/2π)Re Γ′/Γ(1/4+iτ/2) − log π/2π`) and the
completed `Λ(s,χ) = (q/π)^{(s+a_χ)/2}Γ((s+a_χ)/2)L(s,χ)`, the density term for L(s,χ) is
`µ_χ(τ) = (1/2π)Re Γ′/Γ((1+2a_χ)/4 + iτ/2) − log π/2π + (log q)/2π`: µ gains
**+(log q)/2π**. Sanity check: the zero density *increases* with the conductor
(`N_χ(T) ~ (T/π)log(qT/2π)`), so the gain must be positive. The printed minus sign is wrong.

**(b) The exponent.** `Γ((s+a_χ)/2)` at `s = 1/2+iτ` is `Γ((1+2a_χ)/4 + iτ/2)`: `1/4` for
even χ, `3/4` for odd χ. The printed `(1+a_χ)/4` gives `1/2` for odd χ under the standard
convention `a_χ = (1−χ(−1))/2 ∈ {0,1}` — and `a_χ` is used exactly once in the paper and
never defined, so no nonstandard convention can rescue it.

**Downstream: harmless** — the proof only uses `|µ_χ| ≪_q l` and `|χ| ≤ 1`, for which sign
and parity shift are irrelevant; and the Lean Theorem B chain (`Zeta23/ThmE/…`, e.g.
`GammaFactsChiProof.lean`) proves the χ-facts independently. But a six-line proof whose only
two formulas both contain errors is erratum material. The rest of the six lines checks out:
the pairing `ρ ↔ 1−ρ̄` is valid for every primitive χ (conjugation composed with the
functional equation maps zeros of L(·,χ) to zeros of L(·,χ)); `v_{1−ρ̄} = v̄_ρ` survives;
the prime-side majorants only need `|χ(n)| ≤ 1`; the diagonal picks up `|χ(n)|² = 1_{(n,q)=1}`
costing `O_q(1)`; fixed q means no conductor uniformity is required — the paper does **not**
implicitly need the conductor-uniform inputs our G3 closure had to verify, because Theorem B
is a fixed-χ, T → ∞ statement with `O_q` errors throughout. Remark 6.1 is consistent with
Theorem B's statement (rate claim modulo E2 above).

---

## MINOR (3 findings)

### M1. Proposition 4.2's proof (p. 6): the "hence" is false for the margin zeros of I′

**Quote:** "For k ∉ [0,d) one has α_k ∉ [T,2T), hence |Re γ_ρ − α_k| ≥ D_ρ :=
dist(Re γ_ρ, {T,2T})."

The sum runs over zeros with `Re γ_ρ ∈ I′ = [T−√T, 2T+√T)`. For the ≍ √T·L zeros in the
margins `I′ ∖ [T,2T)` the inequality fails badly: a zero at `Re γ_ρ = 2T+√T/2` has
`D_ρ = √T/2` but sits within `h/2 ≈ π/L` of an omitted lattice point `α_{d+1+j}`. The
printed accounting then files these zeros under "the rest satisfy Σ D_ρ^{-3} ≪ L" — using
the false inequality where it does real work. The statement
(`tr G̃ = N(I′) + O_χ(T^{1/2}L²)`) survives via the correct two-line repair: for margin
zeros bound the *in-window* sum directly (`Σ_{k∈[0,d)}|φ̂(γ_ρ−α_k)|² ≪ e^{L/2}L·T^{-3/2}·C_χ²
= o(1)` per zero, distances ≥ √T-ish to the in-window lattice), so each margin zero
contributes at most `m_ρ(1+o(1))` to the discrepancy, total
`≪ N(I′)−N(I) ≪ √T·l ≪ T^{1/2}L²`. Contrast Prop 4.3 (Tail), where the same geometry is
handled correctly (`D := dist(Re γ_ρ, I) ≥ D₀` — distance to the *lattice's* interval).
Statement true, proof step false, easy fix: erratum-letter material as a bullet, not a
standalone erratum.

### M2. §5.1 (5.2) + Prop 5.4's proof: an indicator sandwich that is false for ψ_MT, feeding a dangling "second form"

**Quote ((5.2), p. 7):** "since 1_{[−L/2+w,L/2−w]} ≤ φ² ≤ 1_{[−L/2,L/2]},
(L−2w−|y|)₊ ≤ g(y) ≤ A_φ(y) ≤ (L−|y|)₊."

The lower inequality `1_{[−L/2+w,L/2−w]} ≤ φ²` holds only for `ψ = ψ₀`: for the paper's own
second window, `φ² = ψ_MT(u/L) ≤ cos(√2·u/L) < 1` on the bulk (e.g. `ψ_MT(±1/2) ≈ 0.760`),
so the display is false as stated for one of the two windows fixed in (2.6). It is used only
in the closing paragraph of Prop 5.4's proof ("(L−2w)³/6 + O(L²) = Σ a_n²(L−2w−y_n)₊ ≤ … =
L³/6 + O(L²) … which gives **the second form**") — but Prop 5.4's statement as published has
only **one** form; the "second form" (v1's flat-window evaluation `TL³/6π`) was deleted in
the v2 restructuring and the paragraph deriving it was left behind. Same paragraph carries
"with 1 ≤ w ≤ L/8" although §5.1 fixed `w := 1` — v1's free ramp-width range, vestigial.
Three cosmetic defects with one cause (incomplete v1→v2 surgery); nothing downstream uses
any of them (Theorem 5.7 evaluates `g` by rescaling, not by (5.2)).

### M3. Remark 4.4 (p. 7): "not o(N)" is the wrong comparison

**Quote:** "for the sharp cut-off φ = 1_{[−L/2,L/2]} one has only |φ̂(r−iy)| ≍ X^{|y|/2}/|r|,
and the right-hand side of the first display in the proof of Proposition 4.3 is then
≫ X^{1/2}L log(T/D₀), which is not o(N) for any D₀ = T^{1−ε}."

The quantity `X^{1/2}L log(T/D₀) ≍ √(T/2π)·L·ε log T` **is** `o(N) = o(TL)`. The remark's
substance is right — with only r^{-1} decay the tail's trace norm becomes
`‖Ẽ‖₁ ≫ X^{1/2}log(T/D₀)/L`-scale, which is not `o(1)`, and its effect on `‖G̃‖²_HS` via
`2‖G̃+Ẽ‖_HS‖Ẽ‖_HS ≍ √N·X^{1/2}log(·)` is indeed not `o(N)` — but the comparison as printed
attaches "not o(N)" to a quantity that is o(N). One-clause fix.

---

## NIT (4 findings)

1. **(5.3)'s constant for φ̂.** `C_χ := ‖(φ²)″‖₁` is defined (p. 4) and (5.3) asserts
   `|φ̂(r)| ≤ C_χ/(wr²)`; the two-integrations-by-parts constant for `φ̂` is `‖φ″‖₁`, which
   is not in general ≤ `‖(φ²)″‖₁` (near the ramp foot `(φ²)″ ≈ 2φ′²` while `φ″` is
   sizable). Harmless — every use is `≪_χ` — but as an exact display it is unproven.
2. **χ double duty.** `χ` is the C^∞ ramp throughout §§2–6 ("implied constants depend only
   on χ and ψ") and the Dirichlet character in Theorem B and its proof — in Remark 6.1,
   `T₀(ψ,χ)` sits ten lines below a proof where χ means the character. v1 had no clash
   (noted already in `source-paper-v1v2-diff.md` §5); the published paper kept it.
3. **Lemma 3.4 (Weyl) is vestigial** — stated (p. 6), cited nowhere in the paper.
4. **Date anomaly.** Title page "Date: August 17, 2026" on a PDF whose arXiv banner reads
   "13 Aug 2026" — the internal date postdates the submission stamp by four days.

---

## Task item 4: the non-kernel-checked surface — checked, and clean

**§7.2 numerical ceiling (pp. 13–14).** Exact quote of the caveat:
> "At the cited repository tag (v1.0), the enclosures EnclOK are certified by interval
> arithmetic and are *not* checked by the Lean kernel; what is kernel-checked, given EnclOK,
> is the 255 near-CUE row inequalities |256 S(j) − j| ≤ 3·10⁻⁴⁰, the edge bound
> |D(1)| ≤ 0.82395317 and its sign, and the analytic stability inequality with its constant.
> This is the only place in the paper where a numerical certification enters; the
> formalisation of Theorems A and B is independent of it and depends only on the three
> standard axioms (§1.5)."

This is stated with exactly the right epistemic strength: the conditional structure
(hypotheses `hvalid`, `EnclOK`), the one non-kernel link, and the independence of the main
theorems are all explicit; the abstract's "formally verified in Lean 4" attaches to "the
results" (Theorems A/B), which is accurate. Arithmetic checks: `p₀ ≤ 0.6818287`;
`0.6818287 + 2.55·10⁻⁶·8.2 = 0.68185` < the quoted 0.6819 cap; "ceiling ≈ 0.682" ✓;
"2/3 within 0.016 of the ceiling" (0.68183 − 0.66667 = 0.01516) ✓. **NOT-A-DEFECT.**

**Remark 5.9 taper factors (0.89 at L = 4.4, 0.975 at L = 16).** **The published paper has
no Remark 5.9** — its remarks are 3.3, 4.4, 6.1, 7.1; the effectivity remark is v1-only
content deleted in the v2 restructuring, so there is nothing to report against AF.
Recomputed anyway from v1's own formula (`a²(1+λ₁²/3)/(b+λ₁²J_T)`,
`J_T := 2L⁻³Σ_{n≤X}a_n²g(y_n)`, w = 1) with v1's §8 ramp `ϱ(x) = x − sin(2πx)/2π`:
factor = **0.870** at L = 4.4 (a = 0.7257, b = 0.6874, J_T = 0.1049, λ₁ = 0.9193) and
**0.9734** at L = 16 (a = 0.9246, b = 0.9140, J_T = 0.2552, λ₁ = 0.9764). L = 16 confirms
v1's 0.975 to 2·10⁻³; v1's 0.89 at L = 4.4 is not reproduced under the only profile v1
specifies (Δ ≈ 0.02; the factor is strongly profile-dependent at L = 4.4, where the two
unit ramps cover 45% of the window, and v1's remark never pins ϱ). Moot for the published
paper; would have been a nit against v1.

---

## NOT-A-DEFECT — recomputed and clean (the list matters)

1. **The chain (1.2) and both §6 proofs** (Thm A(i): `rank P₁ ≥ 4trG̃ − 2N(I′) − ‖G̃‖²_HS`
   via `tr P₁ + 2(s₂+p) ≤ s₁+2s₂+2p ≤ N(I′)`; Thm A(ii): the rearrangement
   `3s₁+4(s₂+p) ≥ (4−R)N ⇒ 2(s₁+s₂+p) ≥ (3−R)N`, `N_d ≥ s₁+s₂+2p`) — verified inequality
   by inequality, including `n₊(Q′) ≤ s₂+p` via Lemma 3.1 pull-back.
2. **Lemma 3.2 (rank–trace)** — full proof recomputed (von Neumann pairing, `x² ≥ 2x−1`,
   `q² ≥ 4q−4`, `tr(PQ₊) ≥ 0`, `tr(Q₊Q₋) = 0`); equality case `P = Π₁, Q = 2Π₂` checks
   (`r + 4b` on both sides). The old issue-#7 "counterexample" remains a pdftotext fraction
   misread of v1; v2's c = 2 statement is clean.
3. **Lemma 2.1 (Poisson–Gabor)** — the dual-lattice argument checks: `H = φ_z ∗ φ_{z′}`
   supported in `[−L,L]`, dual frequencies `mL`, `H(±L) = 0` by continuity, so only m = 0
   survives; `Σ_k φ̂(z−α_k)² = aL²` for complex z.
4. **(2.4)** — `max_t (1+t)/√(1/4+t²) = √5 < 3π`, so `|Π_X| ≤ 3√X/(1+|τ|)` holds with room;
   `|P_X| ≤ (3/π)√X < √X`.
5. **(2.5)** — both integrals recomputed exactly; `ℓ₁ = l + 2log2 − 1` is precisely the
   constant that matches `N(T,2T)`; `∫µ² = Tℓ₁²/4π²(1+O(l⁻²))` checks including the linear
   coefficient `4log2−2`.
6. **(5.4)** — `Θ₀ = 4 + 2log(C_χL/4w)`, `∫ϑ²|r| = 8 + 8log(C_χL/4w)`, `∫ϑ² ≤ 8L`: all
   three are exact equalities/inequalities under the stated splits (recomputed; the third
   has slack `−16w/C_χ + 16w/(3C_χ) < 0`).
7. **(5.7)** — `B = l + 4√X` covers `µ + Π_X + P_X` with margin (3 + 3/π < 4).
8. **Prop 5.2's E₁ chain** — `|K²−K∞²| ≤ 2aL²|K_out|`, the lattice geometry
   (`α_{d+1+j} ≥ 2T+jh` since `T+(d+1)h > 2T`; k = d, d+1 handled by `2Θ₀` each), the
   j-sum split — all verified; their constant `10Θ₀² + 6C_χΘ₀/h` is safe (true bound
   `10Θ₀² + 4C_χΘ₀/h`). E₁'s size `L³B²log L` is correctly transcribed. (The defect E2 is
   in the *statement's* packaging of E₂, not in any display of the proof.)
9. **Prop 5.3** — recomputed including the `∫Φ²|x| ≪ log L` truncation pieces.
10. **Prop 5.4's evaluation** — `D` (via `(5.11)`, `∫_{|x|>T}Φ² ≤ C_χ/T`), `O₂`
    (`2/log(nm) ≤ 2/log 4` for prime powers ≥ 2), `O₁` (Montgomery–Vaughan + `δ_n⁻¹ ≤ 2n`
    + `ΣΛ(n)² ≪ XL` gives `≪ L²X`) — all check.
11. **Prop 4.3 (Tail)** — correct throughout (distances measured to the lattice interval;
    `‖Ẽ‖₁ ≪ X^{1/2}L·LT⁻¹/(aL²) ≪ T^{-1/2}`), including the `[Tit86, Thm 9.2]` short-interval
    input. Corollary 4.5 checks.
12. **Lemma 5.6** — `R(ψ₀) = 4/3` and `R(ψ_MT) = 1/2 + (1/√2)cot(1/√2)` recomputed exactly
    (the `G″ = ψ″ + 2ψ = 0` device verified; `∫ψ_MT = √2 sin(1/√2)`,
    `G(0) = cos(1/√2) + (1/√2)sin(1/√2)`). Numerics: `c_MT⁻¹ = 1.3274993`,
    `2 − c_MT⁻¹ = 0.6725007`, `(3−c_MT⁻¹)/2 = 0.8362504` — abstract's 0.6725/0.8362 ✓.
13. **Theorem 5.7's assembly** — the rescaling identities (`b = ∫ψ² + O_χ(1/L)`,
    `g(y) = L(ψ⋆ψ)(y/L) + O_χ(1)`, partial summation to `L³∫₀¹w(ψ⋆ψ)`,
    `2∫₀¹w(ψ⋆ψ) = ∬|u−v|ψψ`) all verified; only the imported Prop 5.2 error is off (E2).
14. **Remark 6.1's second half** — `R_λ(ψ₀) = 1/λ + λ/3`, `H(λ) = 2 − 1/λ − λ/3`,
    H increasing on (0,1]: "no λ < 1 improves the constants" ✓.
15. **Remark 7.1 (ξ′)** — the printed pairs (0.85838, 0.92919) and (0.86864, 0.93432) are
    internally consistent under (2−R, (3−R)/2) (R = 1.14162, 1.13136); the underlying ξ′
    form factor was not independently recomputed (Lean names are cited for both).
16. **§1.3/§1.1 attributions** — Montgomery 2/3 simple under RH [Mon73]; Montgomery–Taylor
    0.6725 [Mon75]; CGdL20's RH-conditional 0.6792 for Nˢ/N (matches our NOTE.md record);
    Wu15's 0.6603 (verified, E3 above); Levinson 1/3, HB79 simple, BCY11 41%, Feng, PRZZ
    on-line 5/12 — all consistent with our literature holdings except the E3 misattribution.
17. **Theorem B substance** (as distinct from its printed proof, E4) — the statement is
    correct and the Lean `Zeta23/ThmE`/`ThmDE` chains prove it from χ-instantiated inputs;
    no conductor-uniformity gap (fixed q).

---

## Assessment: is an erratum note warranted?

**Yes — comfortably, and it is good second-contact material.** The package:

1. **E1 + E2 are ideal erratum content**: purely prose-side, zero damage to any theorem,
   and — the polite lever — *their own Lean repository at the cited tag already proves the
   correct forms* (`prop_cross_PPi: ≤ 6π·LX`; `lem_ends: ≤ C·L·l·log l·(l²+X)`), so the fix
   is "make the PDF match the formalization", not "your paper is wrong". E2 comes with the
   elegant internal witness that Remark 6.1 already uses the corrected error.
2. **E3** is a one-line abstract fix with the PRZZ primary-source quote supplied.
3. **E4** is a two-token fix (`−` → `+`; `(1+a_χ)/4` → `(1+2a_χ)/4`) plus optionally
   defining a_χ.
4. M1–M3 and the nits can ride along as a "we also noticed" list.

Tone note for the eventual letter: every finding should be framed with the shielding
statement — the kernel-checked results are untouched, and in both substantive cases the
formalization is *right* where the prose slipped, which is arguably a selling point of
their own methodology. Suggested order of presentation: E2 (with Remark 6.1 as witness),
E1 (with the Lean constant 6π·LX), E3 (with the PRZZ quote), E4, then minors.
